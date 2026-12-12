import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, Wenjie Fang 2022, arXiv:2207.12906);
-- defining reduction on canonical main db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23
-- (blob 9e35ec19cd4f1d16dc119a4705663964f24ecca5, and ancestor reductions);
-- transfers the certified interval-coverage, inductive prime-power lifting, and pure-ℕ
-- binary-split low-excess certificate framework (Neon 1 cutoff-213 / Neon 3 Erdős #470 proofs).

/-!
# Box Closure for `[(3, 4, false), (7, 1, true), (11, 1, true), (19, 1, false)]` + 4 Primes ≥ 159 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2`:
`closes [(3, 4, false), (7, 1, true), (11, 1, true), (19, 1, false)] 159 4 (10 ^ 21)`.

## Proof outline
1. **Abundancy bounds and exact congruence `Δ ≡ 6 (mod 12)`:**
   Base `3^e₃ · 7 · 11 · 19^e₁₉` (`e₃ ≥ 4`, `e₁₉ ≥ 1`, `σ(7)·σ(11) = 96`), cutoff `159` forces first
   admissible tail `(163, 167, 173, 179)`. Since `σ(3^e₃)/3^e₃ < 3/2` and `σ(19^e₁₉)/19^e₁₉ < 19/18`,
   prefix abundancy is strictly below `152/77`, yielding uniform ordered caps `p₁ < 307` (`25` primes),
   `p₂ < 435` (`46` primes), and global excess ratio `47 · Δ < n`.
   From `96 ∣ σ(n)`, `3 ∣ n`, and `Odd n`, we get `3 ∣ Δ` and `Δ % 4 = 2`, so **`Δ % 12 = 6`**.
2. **`Δ = 18`:** Direct subset witness `{7, 11} ⊆ n.properDivisors` (`7 + 11 = 18`), contradicting `n.Weird`.
3. **`Δ ≥ 30` (100% pure symbolic lifting, zero splits, zero tables):**
   - Certified 19-divisor seed `properDivs6237` (`3⁴ · 7 · 11 = 6,237`, sum `5,379`, covering `[27, 5352]`).
   - Inductive `3^e₃` lift (`base_cover_three_pow`): inserting `{3^(e+1), 7·3^(e+1), 11·3^(e+1), 77·3^e}`
     maintains `[27, S(e₃) - 27]` with `66 · 3^e₃ ≤ S(e₃)` and `5,379 ≤ S(e₃)` for every `e₃ ≥ 4`.
   - Five symmetric prime-power lifts (`19^e₁₉`, `p₁^a₁`, `p₂^a₂`, `p₃^a₃`, `p₄^a₄`) reach `A₅ ⊆ n.properDivisors`
     with `n ≤ 2 · S(A₅)` and `Δ ≤ S(A₅) - 27`, contradicting `n.Weird` by complement.
4. **`Δ = 6` (exact divisibility + 7 chunked pure-`ℕ` binary-split certificates):**
   Since `9, 7, 11, 19 ∣ n` and none divide `6`, `badMod6 (σ(n)) = false`. Size forces `e₃ ≤ 18`;
   `badMod6` kills `e₃ ∈ {4, 5, 9, 11, 14, 17}` (so `e₃ ≥ 6`), forcing `e₁₉ ≤ 5` (then `e₁₉ ∈ {1, 3, 4}`
   via `3 ∣ σ(19²), σ(19⁵)`) and `a₁, a₂, a₃, a₄ ≤ 3`. Across the `19` surviving `(e₃, e₁₉)` bases,
   `primesP1` (`25` primes), `primesP2` (`46` primes), and odd `p₃ ≤ (348 s₂)/(173 D₂)` (`fuel = 12`),
   seven balanced `decide +kernel` chunks (`56,461` total `p₃` checks) prove no integer solution exists.
-/

namespace Erdos470Cutoff159P3P7P11P19H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, divisor sums, and complement pseudoperfectness -/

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

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change p + 1 ≤ 1 + p ^ 1
      rw [pow_one]; omega
    | succ m =>
      have h1 : p + 1 ≤ sigmaPE p (m + 1) := ih (by omega)
      change p + 1 ≤ sigmaPE p (m + 1) + p ^ (m + 2)
      omega

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE, Finset.sum_range_succ, ih]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ e * p := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    have h1 : sigmaPE p (e + 1) * (p - 1) =
        sigmaPE p e * (p - 1) + p ^ (e + 1) * (p - 1) := by
      simp only [sigmaPE, add_mul]
    have h2 : p ^ (e + 1) = p ^ e * p := by ring
    have h3 : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 1) * p := by
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [hq]; simp only [Nat.add_sub_cancel]; ring
    omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp : 2 ≤ p := le_trans hb hbp
  have h1 : sigmaPE p e * (p - 1) < p ^ e * p := sigmaPE_mul_sub_lt hp e
  have h2 : (sigmaPE p e * (b - 1)) * (p - 1) < (p ^ e * b) * (p - 1) := by
    have hmono : b * (p - 1) ≥ (b - 1) * p := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : b' ≤ p' := by omega
      nlinarith
    calc (sigmaPE p e * (b - 1)) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (b - 1) := by ring
      _ < (p ^ e * p) * (b - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * ((b - 1) * p) := by ring
      _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ hmono
      _ = (p ^ e * b) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, sigmaPE_eq_sum]
  rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hmul := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hmul

private lemma coprime_pow_list_prod {p : ℕ} (hp : p.Prime) (e : ℕ)
    (l : List (ℕ × ℕ)) (hpr : ∀ x ∈ l, x.1.Prime) (hlt : ∀ x ∈ l, p < x.1) :
    (p ^ e).Coprime ((l.map fun x => x.1 ^ x.2).prod) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd_p : hd.1.Prime := hpr hd (by simp)
    have hhd_lt : p < hd.1 := hlt hd (by simp)
    have hcop_hd : (p ^ e).Coprime (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd_p).mpr (by omega)).pow e hd.2
    exact hcop_hd.mul_right (ih (fun x hx => hpr x (by simp [hx])) (fun x hx => hlt x (by simp [hx])))

private lemma sum_divisors_list_prod (l : List (ℕ × ℕ))
    (hpr : ∀ x ∈ l, x.1.Prime) (hpw : l.Pairwise (fun x y => x.1 < y.1)) :
    ∑ d ∈ ((l.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d =
      (l.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd_p : hd.1.Prime := hpr hd (by simp)
    have htl_pr : ∀ x ∈ tl, x.1.Prime := fun x hx => hpr x (by simp [hx])
    have hpw' := List.pairwise_cons.mp hpw
    have hcop : (hd.1 ^ hd.2).Coprime ((tl.map fun x => x.1 ^ x.2).prod) :=
      coprime_pow_list_prod hhd_p hd.2 tl htl_pr hpw'.1
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow hhd_p hd.2, ih htl_pr hpw'.2]

private lemma sum_divisors_gt_of_abundant {n : ℕ} (_hn : 0 < n) (hab : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have h1 : n < ∑ d ∈ n.properDivisors, d := hab
  have h2 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

private lemma sum_divisors_lt_of_deficient {n : ℕ} (_hn : 0 < n) (hdef : n.Deficient) :
    ∑ d ∈ n.divisors, d < 2 * n := by
  have h1 : ∑ d ∈ n.properDivisors, d < n := hdef
  have h2 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

private lemma not_weird_of_excess_subset {n : ℕ} (hn : 0 < n) (hWeird : n.Weird)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) : False := by
  have hsum_all : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : 2 * n < ∑ d ∈ n.divisors, d := sum_divisors_gt_of_abundant hn hWeird.1
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d = n := by
    have hpart := Finset.sum_sdiff hT_sub (f := id)
    dsimp only [id] at hpart
    omega
  exact hWeird.2 ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, hsdiff⟩

/- ### Part 2: Exact pure-`ℕ` binary-split certificate for `Δ = 6` -/

private def badMod6 (s : ℕ) : Bool :=
  decide (s % 9 = 0) || decide (s % 7 = 0) || decide (s % 11 = 0) || decide (s % 19 = 0)

private def exps3 : List ℕ := [1, 2, 3]

private def checkLeaf6 (m3 s3 p3 : ℕ) : Bool :=
  if !(decide (s3 < 2 * m3)) || !(decide (2 * m3 * (p3 + 1) < s3 * (p3 + 2))) then true
  else
    let D := 2 * m3 - s3
    let q := s3 / D + 1
    let ok1 :=
      decide ((s3 - 6) % D ≠ 0) ||
      decide ((s3 - 6) / D ≤ p3) ||
      decide (LIMIT ≤ m3 * ((s3 - 6) / D))
    let ok2 :=
      decide (LIMIT ≤ m3 * q * q) ||
      decide (s3 * (q * q + q + 1) ≠ 2 * m3 * q * q + 6)
    let ok3 :=
      decide (LIMIT ≤ m3 * q * q * q) ||
      decide (s3 * (q * q * q + q * q + q + 1) ≠ 2 * m3 * q * q * q + 6)
    decide (6 < s3) && ok1 && ok2 && ok3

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

private lemma leaf6_no_sol {m3 s3 p3 p4 a4 : ℕ}
    (hck : checkLeaf6 m3 s3 p3 = true)
    (hs3_lt : s3 < 2 * m3)
    (hab3 : 2 * m3 * (p3 + 1) < s3 * (p3 + 2))
    (hp34 : p3 + 2 ≤ p4)
    (ha4_lo : 1 ≤ a4) (ha4_hi : a4 ≤ 3)
    (hn_lt : m3 * p4 ^ a4 < LIMIT)
    (heq : s3 * sigmaPE p4 a4 = 2 * (m3 * p4 ^ a4) + 6) : False := by
  unfold checkLeaf6 at hck
  have hcond : (!(decide (s3 < 2 * m3)) || !(decide (2 * m3 * (p3 + 1) < s3 * (p3 + 2)))) = false := by
    rw [decide_eq_true hs3_lt, decide_eq_true hab3]; rfl
  rw [if_neg (by rw [hcond]; decide)] at hck
  set D := 2 * m3 - s3
  have hD_pos : 0 < D := by dsimp only [D]; omega
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hDlt, hok1⟩, hok2⟩, hok3⟩
  have hs3_gt : 6 < s3 := of_decide_eq_true hDlt
  have ha4_cases : a4 = 1 ∨ a4 = 2 ∨ a4 = 3 := by omega
  rcases ha4_cases with rfl | rfl | rfl
  · have hsig1 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hmul : D * p4 = s3 - 6 := by
      rw [hsig1, pow_one, mul_add, mul_one] at heq
      have hadd : D * p4 + s3 * p4 = 2 * (m3 * p4) := by
        rw [← add_mul, show D + s3 = 2 * m3 by dsimp only [D]; omega]; ring
      clear * - heq hadd hs3_gt; omega
    have hmod0 : (s3 - 6) % D = 0 := by rw [← hmul, Nat.mul_mod_right]
    have hdiv_eq : (s3 - 6) / D = p4 := by rw [← hmul, Nat.mul_div_cancel_left p4 hD_pos]
    rw [pow_one] at hn_lt
    rcases Bool.or_eq_true_iff.mp hok1 with h12 | hlim
    · rcases Bool.or_eq_true_iff.mp h12 with hmod | hle
      · exact (of_decide_eq_true hmod) hmod0
      · have := of_decide_eq_true hle; rw [hdiv_eq] at this; omega
    · have := of_decide_eq_true hlim; rw [hdiv_eq] at this; omega
  · have hsig2 : sigmaPE p4 2 = p4 * p4 + p4 + 1 := by simp [sigmaPE]; ring
    have hpow2 : p4 ^ 2 = p4 * p4 := by ring
    rw [hsig2, hpow2] at heq
    have hDp4 : D * (p4 * p4) = s3 * p4 + (s3 - 6) := by
      rw [mul_add, mul_add, mul_one] at heq
      have hadd : D * (p4 * p4) + s3 * (p4 * p4) = 2 * (m3 * (p4 * p4)) := by
        rw [← add_mul, show D + s3 = 2 * m3 by dsimp only [D]; omega]; ring
      clear * - heq hadd hs3_gt; omega
    have hgt_s : s3 < D * p4 := by
      have h1 : s3 * p4 < (D * p4) * p4 := by
        have : (D * p4) * p4 = D * (p4 * p4) := by ring
        rw [this, hDp4]; clear * - hs3_gt; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlt_sD : D * p4 < s3 + D := by
      have h1 : (D * p4) * p4 < (s3 + D) * p4 := by
        have : (D * p4) * p4 = D * (p4 * p4) := by ring
        rw [this, hDp4, add_mul]; clear * - hgt_s hs3_gt; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hp4_eq : p4 = s3 / D + 1 := q_unique_of_bounds hD_pos hgt_s hlt_sD
    rw [hpow2] at hn_lt
    rcases Bool.or_eq_true_iff.mp hok2 with hlim | hneq
    · have h1 := of_decide_eq_true hlim
      rw [← hp4_eq] at h1
      have : m3 * p4 * p4 = m3 * (p4 * p4) := by ring
      omega
    · have h1 := of_decide_eq_true hneq
      rw [← hp4_eq] at h1
      have : 2 * m3 * p4 * p4 + 6 = 2 * (m3 * (p4 * p4)) + 6 := by ring
      exact h1 (by rw [heq, this])
  · have hsig3 : sigmaPE p4 3 = p4 * p4 * p4 + p4 * p4 + p4 + 1 := by simp [sigmaPE]; ring
    have hpow3 : p4 ^ 3 = p4 * p4 * p4 := by ring
    rw [hsig3, hpow3] at heq
    have hDp4 : D * (p4 * p4 * p4) = s3 * (p4 * p4) + s3 * p4 + (s3 - 6) := by
      rw [mul_add, mul_add, mul_add, mul_one] at heq
      have hadd : D * (p4 * p4 * p4) + s3 * (p4 * p4 * p4) = 2 * (m3 * (p4 * p4 * p4)) := by
        rw [← add_mul, show D + s3 = 2 * m3 by dsimp only [D]; omega]; ring
      clear * - heq hadd hs3_gt; omega
    have hgt_s : s3 < D * p4 := by
      have h1 : s3 * (p4 * p4) < (D * p4) * (p4 * p4) := by
        have : (D * p4) * (p4 * p4) = D * (p4 * p4 * p4) := by ring
        rw [this, hDp4]; clear * - hs3_gt; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlt_sD : D * p4 < s3 + D := by
      have hsub_lt : (p4 * p4 + p4 + 1) * (p4 - 1) < p4 * p4 * p4 := by
        have hmul : (p4 * p4 + p4 + 1) * (p4 - 1) + 1 = p4 * p4 * p4 := by
          obtain ⟨q4, hq4⟩ : ∃ q4, p4 = q4 + 1 := ⟨p4 - 1, by omega⟩
          rw [hq4]; simp only [Nat.add_sub_cancel]; ring
        omega
      have hD_le : D * (p4 * p4 * p4) ≤ s3 * (p4 * p4 + p4 + 1) := by
        have : s3 * (p4 * p4 + p4 + 1) = s3 * (p4 * p4) + s3 * p4 + s3 := by ring
        rw [this, hDp4]; omega
      have h1 : (D * (p4 - 1)) * (p4 * p4 * p4) < s3 * (p4 * p4 * p4) := by
        calc (D * (p4 - 1)) * (p4 * p4 * p4)
            = (D * (p4 * p4 * p4)) * (p4 - 1) := by ring
          _ ≤ (s3 * (p4 * p4 + p4 + 1)) * (p4 - 1) := Nat.mul_le_mul_right _ hD_le
          _ = s3 * ((p4 * p4 + p4 + 1) * (p4 - 1)) := by ring
          _ < s3 * (p4 * p4 * p4) := Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)
      have h2 : D * (p4 - 1) < s3 := Nat.lt_of_mul_lt_mul_right h1
      have h3 : D * (p4 - 1) + D = D * p4 := by
        have : (p4 - 1) + 1 = p4 := by omega
        calc D * (p4 - 1) + D = D * ((p4 - 1) + 1) := by ring
          _ = D * p4 := by rw [this]
      omega
    have hp4_eq : p4 = s3 / D + 1 := q_unique_of_bounds hD_pos hgt_s hlt_sD
    rw [hpow3] at hn_lt
    rcases Bool.or_eq_true_iff.mp hok3 with hlim | hneq
    · have h1 := of_decide_eq_true hlim
      rw [← hp4_eq] at h1
      have : m3 * p4 * p4 * p4 = m3 * (p4 * p4 * p4) := by ring
      omega
    · have h1 := of_decide_eq_true hneq
      rw [← hp4_eq] at h1
      have : 2 * m3 * p4 * p4 * p4 + 6 = 2 * (m3 * (p4 * p4 * p4)) + 6 := by ring
      exact h1 (by rw [heq, this])

private def checkP3At (m2 s2 p3 : ℕ) : Bool :=
  exps3.all fun a3 =>
    let m3 := m2 * p3 ^ a3
    if LIMIT ≤ m3 * (p3 + 2) then true
    else
      let s3 := s2 * sigmaPE p3 a3
      if badMod6 s3 then true
      else checkLeaf6 m3 s3 p3

private def checkP3Range (m2 s2 base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, len =>
    if len = 0 then true
    else
      let p3_lo := base + 2 * lo
      if LIMIT ≤ m2 * p3_lo * (p3_lo + 2) then true
      else if len = 1 then
        checkP3At m2 s2 p3_lo
      else
        let half := len / 2
        checkP3Range m2 s2 base fuel lo half &&
        checkP3Range m2 s2 base fuel (lo + half) (len - half)

private lemma checkP3Range_sound {m2 s2 base : ℕ} :
    ∀ fuel lo len k,
      checkP3Range m2 s2 base fuel lo len = true →
      lo ≤ k → k < lo + len →
      m2 * (base + 2 * k) * (base + 2 * k + 2) < LIMIT →
      checkP3At m2 s2 (base + 2 * k) = true
  | 0, _, _, _, hck, _, _, _ => by simp [checkP3Range] at hck
  | fuel + 1, lo, len, k, hck, hlo, hhi, hlim => by
    unfold checkP3Range at hck
    by_cases hlen0 : len = 0
    · omega
    rw [if_neg hlen0] at hck
    by_cases hlim_lo : LIMIT ≤ m2 * (base + 2 * lo) * (base + 2 * lo + 2)
    · exfalso
      have hmono : m2 * (base + 2 * lo) * (base + 2 * lo + 2) ≤
          m2 * (base + 2 * k) * (base + 2 * k + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m2 (by omega)) (by omega)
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
    · exact checkP3Range_sound fuel lo half k hck.1 hlo hk_lt hlim
    · exact checkP3Range_sound fuel (lo + half) (len - half) k hck.2 (by omega) (by omega) hlim

private def primesP1 : List ℕ :=
  [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def primesP2 : List ℕ :=
  [167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433]

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private lemma primesP1_sieve :
    (List.range 144).all (fun k =>
      let p := 163 + k
      smallDivs.any (fun d => decide (p % d = 0)) || primesP1.contains p) = true := by
  decide +kernel

private lemma primesP2_sieve :
    (List.range 268).all (fun k =>
      let p := 167 + k
      smallDivs.any (fun d => decide (p % d = 0)) || primesP2.contains p) = true := by
  decide +kernel

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (hlo : 163 ≤ p) (hhi : p < 307) :
    p ∈ primesP1 := by
  have hk : p - 163 ∈ List.range 144 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primesP1_sieve (p - 163) hk
  have hp_eq : 163 + (p - 163) = p := by omega
  dsimp only at hall
  rw [hp_eq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hdiv | hmem
  · exfalso
    obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
    have hd_bounds : 2 ≤ d ∧ d ≤ 19 := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega
  · exact List.contains_iff_mem.mp hmem

private lemma mem_primesP2 {p : ℕ} (hp : p.Prime) (hlo : 167 ≤ p) (hhi : p < 435) :
    p ∈ primesP2 := by
  have hk : p - 167 ∈ List.range 268 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primesP2_sieve (p - 167) hk
  have hp_eq : 167 + (p - 167) = p := by omega
  dsimp only at hall
  rw [hp_eq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hdiv | hmem
  · exfalso
    obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
    have hd_bounds : 2 ≤ d ∧ d ≤ 19 := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega
  · exact List.contains_iff_mem.mp hmem

private def checkP2A2 (m1 s1 p2 a2 : ℕ) : Bool :=
  let m2 := m1 * p2 ^ a2
  if LIMIT ≤ m2 * (p2 + 2) * (p2 + 4) then true
  else
    let s2 := s1 * sigmaPE p2 a2
    if badMod6 s2 then true
    else if !(decide (s2 < 2 * m2)) || !(decide (2 * m2 * (p2 + 1) * (p2 + 3) < s2 * (p2 + 2) * (p2 + 4))) then true
    else
      let D2 := 2 * m2 - s2
      let p3_hi := (348 * s2) / (173 * D2)
      if p3_hi < p2 + 2 then true
      else
        let len := (p3_hi - (p2 + 2)) / 2 + 1
        checkP3Range m2 s2 (p2 + 2) 12 0 len

private def checkP1A1 (m0 s0 p1 a1 : ℕ) : Bool :=
  let m1 := m0 * p1 ^ a1
  if LIMIT ≤ m1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
  else
    let s1 := s0 * sigmaPE p1 a1
    if badMod6 s1 then true
    else if !(decide (s1 < 2 * m1)) ||
        !(decide (2 * m1 * (p1 + 1) * (p1 + 3) * (p1 + 5) < s1 * (p1 + 2) * (p1 + 4) * (p1 + 6))) then true
    else
      primesP2.all fun p2 =>
        if p2 < p1 + 2 then true
        else exps3.all fun a2 => checkP2A2 m1 s1 p2 a2

private def checkBase6 (e3 e19 : ℕ) : Bool :=
  let m0 := 3 ^ e3 * 77 * 19 ^ e19
  let s0 := sigmaPE 3 e3 * 96 * sigmaPE 19 e19
  primesP1.all fun p1 => exps3.all fun a1 => checkP1A1 m0 s0 p1 a1

private lemma delta6_c1_ok : checkBase6 6 1 = true ∧ checkBase6 6 4 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private lemma delta6_c2_ok : checkBase6 6 3 = true := by decide +kernel

private lemma delta6_c3_ok : checkBase6 7 1 = true ∧ checkBase6 7 3 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private lemma delta6_c4_ok : checkBase6 7 4 = true ∧ checkBase6 8 1 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private lemma delta6_c5_ok : checkBase6 8 3 = true ∧ checkBase6 8 4 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private lemma delta6_c6_ok :
    checkBase6 10 1 = true ∧ checkBase6 10 3 = true ∧ checkBase6 10 4 = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma delta6_c7_ok :
    checkBase6 12 1 = true ∧ checkBase6 12 3 = true ∧ checkBase6 13 1 = true ∧
    checkBase6 13 3 = true ∧ checkBase6 15 1 = true ∧ checkBase6 16 1 = true ∧
    checkBase6 18 1 = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/- ### Part 3: Certified interval coverage, inductive `3^e₃` lift, and symmetric lifting -/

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
    intro j hj
    simp only [addIv, List.mem_singleton] at hj
    subst hj; exact hiv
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
    exact ih (addIv hd acc) (fun k hk => hxs k (List.mem_cons_of_mem hd hk))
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
    rw [Finset.sum_insert (fun hmem => hx (hT_sub hmem)), hT_sum]
    omega
  · intro j hj t ht1 ht2
    obtain ⟨T, hT_sub, hT_sum⟩ := hvs j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.subset_insert x S), hT_sum⟩

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma subsetSumIvs_valid : ∀ L : List ℕ, L.Nodup → ValidIvs L.toFinset (subsetSumIvs L)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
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
    intro hx
    exact absurd (List.contains_iff_mem.mpr hx) (by rw [h.1]; decide)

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
  · rw [toFinset_sum_eq_list_sum L hL_nd]
    exact of_decide_eq_true hsum
  · obtain ⟨iv, hiv_mem, hiv_ok⟩ := List.any_eq_true.mp hcov
    simp only [Bool.and_eq_true] at hiv_ok
    have hlo : iv.1 ≤ lo := of_decide_eq_true hiv_ok.1
    have hhi : hi ≤ iv.2 := of_decide_eq_true hiv_ok.2
    intro t ht1 ht2
    exact subsetSumIvs_valid L hL_nd iv hiv_mem t (le_trans hlo ht1) (le_trans ht2 hhi)

private def properDivs6237 : List ℕ :=
  [2079, 891, 693, 567, 297, 231, 189, 99, 81, 77, 63, 33, 27, 21, 11, 9, 7, 3, 1]

private lemma seed6237_ok : checkSeed properDivs6237 6237 5379 27 5352 = true := by decide +kernel

private lemma seed6237_cov :
    (∀ d ∈ properDivs6237.toFinset, d ∣ 6237 ∧ d < 6237) ∧
    (∑ d ∈ properDivs6237.toFinset, d = 5379) ∧
    (∀ t, 27 ≤ t → t ≤ 5352 → ∃ T ⊆ properDivs6237.toFinset, ∑ x ∈ T, x = t) :=
  seed_valid seed6237_ok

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
    rw [Finset.sum_insert (fun hm => hx (hT_sub hm)), hT_sum]
    omega

private lemma base_cover_three_pow :
    ∀ k : ℕ, ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 ^ (4 + k) * 77 ∧ d < 3 ^ (4 + k) * 77) ∧
      (∑ d ∈ A, d = 96 * sigmaPE 3 (4 + k) - 77 * 3 ^ (4 + k)) ∧
      (66 * 3 ^ (4 + k) ≤ ∑ d ∈ A, d) ∧
      (5379 ≤ ∑ d ∈ A, d) ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
  | 0 => by
    obtain ⟨hdiv, hsum, hcov⟩ := seed6237_cov
    refine ⟨properDivs6237.toFinset, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hdiv
    · rw [hsum]; decide
    · rw [hsum]; decide
    · rw [hsum]
    · rw [hsum]; exact hcov
  | k + 1 => by
    obtain ⟨A, hA_div, hA_sum, hA_66, hA_5379, hA_cov⟩ := base_cover_three_pow k
    set e := 4 + k
    have he_ge4 : 4 ≤ e := by omega
    have h3e_ge81 : 81 ≤ 3 ^ e := by
      calc 81 = 3 ^ 4 := by decide
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) he_ge4
    have hndvd_A : ∀ d ∈ A, ¬ 3 ^ (e + 1) ∣ d := by
      intro d hd h3d
      have h1 := dvd_trans h3d (hA_div d hd).1
      have hcop : (3 ^ (e + 1)).Coprime 77 :=
        (by decide : Nat.Coprime 3 77).pow_left (e + 1)
      have h2 : 3 ^ (e + 1) ∣ 3 ^ e := hcop.dvd_of_dvd_mul_right h1
      have hle := Nat.le_of_dvd (by positivity) h2
      have hlt : 3 ^ e < 3 ^ (e + 1) := by rw [pow_succ]; omega
      omega
    set x1 := 3 ^ (e + 1)
    set x2 := 7 * 3 ^ (e + 1)
    set x3 := 11 * 3 ^ (e + 1)
    set x4 := 77 * 3 ^ e
    have hx1_eq : x1 = 3 * 3 ^ e := by dsimp only [x1]; rw [pow_succ]; ring
    have hx2_eq : x2 = 21 * 3 ^ e := by dsimp only [x2]; rw [pow_succ]; ring
    have hx3_eq : x3 = 33 * 3 ^ e := by dsimp only [x3]; rw [pow_succ]; ring
    have hx1_nmem : x1 ∉ A := fun h => hndvd_A x1 h (dvd_refl x1)
    have hx2_nmem : x2 ∉ insert x1 A := by
      intro h
      rcases Finset.mem_insert.mp h with heq | hm
      · omega
      · exact hndvd_A x2 hm ⟨7, by dsimp only [x2]; ring⟩
    have hx3_nmem : x3 ∉ insert x2 (insert x1 A) := by
      intro h
      rcases Finset.mem_insert.mp h with heq | h1
      · omega
      · rcases Finset.mem_insert.mp h1 with heq | hm
        · omega
        · exact hndvd_A x3 hm ⟨11, by dsimp only [x3]; ring⟩
    have hx4_nmem : x4 ∉ insert x3 (insert x2 (insert x1 A)) := by
      intro h
      rcases Finset.mem_insert.mp h with heq | h1
      · omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · omega
        · rcases Finset.mem_insert.mp h2 with heq | hm
          · omega
          · have hlt := (hA_div x4 hm).2
            have : x4 = 3 ^ e * 77 := by dsimp only [x4]; ring
            omega
    set A1 := insert x1 A
    set A2 := insert x2 A1
    set A3 := insert x3 A2
    set A4 := insert x4 A3
    have hS1 : ∑ d ∈ A1, d = (∑ d ∈ A, d) + x1 := by rw [Finset.sum_insert hx1_nmem]; ring
    have hS2 : ∑ d ∈ A2, d = (∑ d ∈ A1, d) + x2 := by rw [Finset.sum_insert hx2_nmem]; ring
    have hS3 : ∑ d ∈ A3, d = (∑ d ∈ A2, d) + x3 := by rw [Finset.sum_insert hx3_nmem]; ring
    have hS4 : ∑ d ∈ A4, d = (∑ d ∈ A3, d) + x4 := by rw [Finset.sum_insert hx4_nmem]; ring
    have hC1 := cover_insert_sym hx1_nmem (by clear * - hA_66 h3e_ge81 hx1_eq; omega) hA_cov
    have hC2 := cover_insert_sym hx2_nmem (by rw [hS1]; clear * - hA_66 h3e_ge81 hx1_eq hx2_eq; omega) hC1
    have hC3 := cover_insert_sym hx3_nmem (by rw [hS2, hS1]; clear * - hA_66 h3e_ge81 hx1_eq hx2_eq hx3_eq; omega) hC2
    have hC4 := cover_insert_sym hx4_nmem (by rw [hS3, hS2, hS1]; clear * - hA_66 h3e_ge81 hx1_eq hx2_eq hx3_eq; dsimp only [x4]; omega) hC3
    have hS4_eq : ∑ d ∈ A4, d = (∑ d ∈ A, d) + 134 * 3 ^ e := by
      rw [hS4, hS3, hS2, hS1, hx1_eq, hx2_eq, hx3_eq]; dsimp only [x4]; ring
    have h3_succ : 3 ^ (4 + (k + 1)) = 3 * 3 ^ e := by
      have : 4 + (k + 1) = e + 1 := by dsimp only [e]; omega
      rw [this, pow_succ]; ring
    have hsig_ge : 77 * 3 ^ e ≤ 96 * sigmaPE 3 e := by
      have := sigmaPE_ge_pow 3 e; omega
    refine ⟨A4, ?_, ?_, ?_, ?_, hC4⟩
    · intro d hd
      have hM : 3 ^ (4 + (k + 1)) * 77 = 3 ^ (e + 1) * 77 := by
        have : 4 + (k + 1) = e + 1 := by dsimp only [e]; omega
        rw [this]
      rw [hM]
      rcases Finset.mem_insert.mp hd with rfl | h1
      · refine ⟨⟨3, by dsimp only [x4]; rw [pow_succ]; ring⟩, ?_⟩
        dsimp only [x4]; rw [pow_succ]; omega
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · refine ⟨⟨7, by dsimp only [x3]; ring⟩, ?_⟩
          dsimp only [x3]; omega
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · refine ⟨⟨11, by dsimp only [x2]; ring⟩, ?_⟩
            dsimp only [x2]; omega
          · rcases Finset.mem_insert.mp h3 with rfl | hm
            · refine ⟨⟨77, by dsimp only [x1]⟩, ?_⟩
              dsimp only [x1]; omega
            · obtain ⟨hdvd, hlt⟩ := hA_div d hm
              refine ⟨dvd_trans hdvd ⟨3, by rw [pow_succ]; ring⟩, ?_⟩
              rw [pow_succ]; omega
    · rw [hS4_eq, hA_sum]
      have he1 : 4 + (k + 1) = e + 1 := by dsimp only [e]; omega
      rw [he1]
      have hsig_step : sigmaPE 3 (e + 1) = sigmaPE 3 e + 3 ^ (e + 1) := rfl
      have hpow_step : 3 ^ (e + 1) = 3 * 3 ^ e := by rw [pow_succ]; ring
      rw [hsig_step, hpow_step]
      omega
    · rw [hS4_eq, h3_succ]; omega
    · rw [hS4_eq]; omega

private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    change sigmaPE p (k + 1) + p ^ (k + 2) = 1 + p * (sigmaPE p k + p ^ (k + 1))
    rw [ih]; ring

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

/- ### Part 4: Elimination of `Δ = 6` via exact divisibility & 7 certified chunks -/

private lemma delta6_elim
    {e3 e19 a1 a2 a3 a4 p1 p2 p3 p4 n : ℕ}
    (he3_lo : 4 ≤ e3) (he19_lo : 1 ≤ e19)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3) (ha4_pos : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (_hp4_p : p4.Prime)
    (_hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3) (_hp4_odd : Odd p4)
    (hp1_163 : 163 ≤ p1) (hp2_167 : 167 ≤ p2) (hp3_173 : 173 ≤ p3) (hp4_179 : 179 ≤ p4)
    (hp1_lt : p1 < 307) (hp2_lt : p2 < 435)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_def : n = 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient)
    (heq6 : ∑ d ∈ n.divisors, d = 2 * n + 6)
    (hsig_n : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 96 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    False := by
  set s0 := sigmaPE 3 e3 * 96 * sigmaPE 19 e19
  set s1 := s0 * sigmaPE p1 a1
  set s2 := s1 * sigmaPE p2 a2
  set s3 := s2 * sigmaPE p3 a3
  set s4 := s3 * sigmaPE p4 a4
  have hs4_eq : ∑ d ∈ n.divisors, d = s4 := hsig_n
  have heq_sig : s4 = 2 * (3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 6 := by
    rw [← hs4_eq, heq6, hn_def]
  have hndvd9 : s4 % 9 ≠ 0 := by
    have h9pow : 9 ∣ 3 ^ e3 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he3_lo
      exact ⟨3 ^ (2 + k), by rw [show 4 + k = 2 + (2 + k) by omega, pow_add]; norm_num⟩
    have hn9 : 9 ∣ 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9pow _) _) _) _) _) _
    rcases hn9 with ⟨k, hk⟩
    have h1 : s4 = 2 * (9 * k) + 6 := by rw [← hk]; exact heq_sig
    omega
  have hndvd7 : s4 % 7 ≠ 0 := by
    have hn7 : 7 ∣ 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 7 ∣ 77) _) _) _) _) _) _
    rcases hn7 with ⟨k, hk⟩
    have h1 : s4 = 2 * (7 * k) + 6 := by rw [← hk]; exact heq_sig
    omega
  have hndvd11 : s4 % 11 ≠ 0 := by
    have hn11 : 11 ∣ 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 11 ∣ 77) _) _) _) _) _) _
    rcases hn11 with ⟨k, hk⟩
    have h1 : s4 = 2 * (11 * k) + 6 := by rw [← hk]; exact heq_sig
    omega
  have hndvd19 : s4 % 19 ≠ 0 := by
    have h19p : 19 ∣ 19 ^ e19 := dvd_pow_self 19 (by omega)
    have hn19 : 19 ∣ 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h19p _) _) _) _) _
    rcases hn19 with ⟨k, hk⟩
    have h1 : s4 = 2 * (19 * k) + 6 := by rw [← hk]; exact heq_sig
    omega
  have hbad_of_dvd : ∀ x, x ∣ s4 → badMod6 x = false := by
    intro x hx
    have hnd : ∀ q, s4 % q ≠ 0 → ¬ (x % q = 0) := fun q hq hxq =>
      hq (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hxq) hx))
    unfold badMod6
    rw [decide_eq_false (hnd 9 hndvd9), decide_eq_false (hnd 7 hndvd7),
        decide_eq_false (hnd 11 hndvd11), decide_eq_false (hnd 19 hndvd19)]
    rfl
  have hs3_dvd : s3 ∣ s4 := dvd_mul_right s3 _
  have hs2_dvd : s2 ∣ s4 := dvd_trans (dvd_mul_right s2 _) hs3_dvd
  have hs1_dvd : s1 ∣ s4 := dvd_trans (dvd_mul_right s1 _) hs2_dvd
  have hs0_dvd : s0 ∣ s4 := dvd_trans (dvd_mul_right s0 _) hs1_dvd
  have hbad3 : badMod6 s3 = false := hbad_of_dvd s3 hs3_dvd
  have hbad2 : badMod6 s2 = false := hbad_of_dvd s2 hs2_dvd
  have hbad1 : badMod6 s1 = false := hbad_of_dvd s1 hs1_dvd
  have hbad0 : badMod6 s0 = false := hbad_of_dvd s0 hs0_dvd
  have hbad3_96 : badMod6 (sigmaPE 3 e3 * 96) = false :=
    hbad_of_dvd _ (dvd_trans (dvd_mul_right _ _) hs0_dvd)
  have hbad19_96 : badMod6 (96 * sigmaPE 19 e19) = false :=
    hbad_of_dvd _ (dvd_trans ⟨sigmaPE 3 e3, by dsimp only [s0]; ring⟩ hs0_dvd)
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by
    calc p4 = p4 ^ 1 := (pow_one p4).symm
      _ ≤ p4 ^ a4 := Nat.pow_le_pow_right (by omega) ha4_pos
  have h19_le_pow : 19 ≤ 19 ^ e19 := by
    calc 19 = 19 ^ 1 := (pow_one 19).symm
      _ ≤ 19 ^ e19 := Nat.pow_le_pow_right (by omega) he19_lo
  -- Upper bound e3 <= 18
  have he3_le18 : e3 ≤ 18 := by
    by_contra hgt
    have h19 : 19 ≤ e3 := by omega
    have hle : 3 ^ 19 * 77 * 19 * 163 * 167 * 173 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 77 (Nat.pow_le_pow_right (by omega) h19)) h19_le_pow)
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow))
        (le_trans hp3_173 hp3_le_pow)) (le_trans hp4_179 hp4_le_pow)
    have hbig : LIMIT ≤ 3 ^ 19 * 77 * 19 * 163 * 167 * 173 * 179 := by norm_num [LIMIT]
    omega
  -- Filter e3 via badMod6 (sigmaPE 3 e3 * 96) = false
  have he3_valid : e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 10 ∨ e3 = 12 ∨ e3 = 13 ∨ e3 = 15 ∨ e3 = 16 ∨ e3 = 18 := by
    interval_cases e3
    · exact absurd hbad3_96 (by decide)
    · exact absurd hbad3_96 (by decide)
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · exact absurd hbad3_96 (by decide)
    · right; right; right; left; rfl
    · exact absurd hbad3_96 (by decide)
    · right; right; right; right; left; rfl
    · right; right; right; right; right; left; rfl
    · exact absurd hbad3_96 (by decide)
    · right; right; right; right; right; right; left; rfl
    · right; right; right; right; right; right; right; left; rfl
    · exact absurd hbad3_96 (by decide)
    · right; right; right; right; right; right; right; right; rfl
  have he3_ge6 : 6 ≤ e3 := by
    rcases he3_valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h3_6_le : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_ge6
  -- Upper bound e19 <= 5 for e3 >= 6, then filter to {1, 3, 4}
  have he19_le5 : e19 ≤ 5 := by
    by_contra hgt
    have h6 : 6 ≤ e19 := by omega
    have hle : 3 ^ 6 * 77 * 19 ^ 6 * 163 * 167 * 173 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 77 h3_6_le) (Nat.pow_le_pow_right (by omega) h6))
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow))
        (le_trans hp3_173 hp3_le_pow)) (le_trans hp4_179 hp4_le_pow)
    have hbig : LIMIT ≤ 3 ^ 6 * 77 * 19 ^ 6 * 163 * 167 * 173 * 179 := by norm_num [LIMIT]
    omega
  have he19_valid : e19 = 1 ∨ e19 = 3 ∨ e19 = 4 := by
    interval_cases e19
    · left; rfl
    · exact absurd hbad19_96 (by decide)
    · right; left; rfl
    · right; right; rfl
    · exact absurd hbad19_96 (by decide)
  -- Size bounds a1, a2, a3, a4 <= 3 for e3 >= 6
  have ha1_le3 : a1 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a1 := by omega
    have hpow : 163 ^ 4 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_163 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 3 ^ 6 * 77 * 19 * 163 ^ 4 * 167 * 173 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 77 h3_6_le) h19_le_pow) hpow)
        (le_trans hp2_167 hp2_le_pow)) (le_trans hp3_173 hp3_le_pow)) (le_trans hp4_179 hp4_le_pow)
    have hbig : LIMIT ≤ 3 ^ 6 * 77 * 19 * 163 ^ 4 * 167 * 173 * 179 := by norm_num [LIMIT]
    omega
  have ha2_le3 : a2 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a2 := by omega
    have hpow : 167 ^ 4 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp2_167 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 3 ^ 6 * 77 * 19 * 163 * 167 ^ 4 * 173 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 77 h3_6_le) h19_le_pow)
        (le_trans hp1_163 hp1_le_pow)) hpow) (le_trans hp3_173 hp3_le_pow)) (le_trans hp4_179 hp4_le_pow)
    have hbig : LIMIT ≤ 3 ^ 6 * 77 * 19 * 163 * 167 ^ 4 * 173 * 179 := by norm_num [LIMIT]
    omega
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a3 := by omega
    have hpow : 173 ^ 4 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left hp3_173 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 3 ^ 6 * 77 * 19 * 163 * 167 * 173 ^ 4 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 77 h3_6_le) h19_le_pow)
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow)) hpow) (le_trans hp4_179 hp4_le_pow)
    have hbig : LIMIT ≤ 3 ^ 6 * 77 * 19 * 163 * 167 * 173 ^ 4 * 179 := by norm_num [LIMIT]
    omega
  have ha4_le3 : a4 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a4 := by omega
    have hpow : 179 ^ 4 ≤ p4 ^ a4 :=
      le_trans (Nat.pow_le_pow_left hp4_179 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 3 ^ 6 * 77 * 19 * 163 * 167 * 173 * 179 ^ 4 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 77 h3_6_le) h19_le_pow)
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow)) (le_trans hp3_173 hp3_le_pow)) hpow
    have hbig : LIMIT ≤ 3 ^ 6 * 77 * 19 * 163 * 167 * 173 * 179 ^ 4 := by norm_num [LIMIT]
    omega
  have ha1_mem : a1 ∈ exps3 := by
    have : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have ha2_mem : a2 ∈ exps3 := by
    have : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have ha3_mem : a3 ∈ exps3 := by
    have : a3 = 1 ∨ a3 = 2 ∨ a3 = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  -- Size check on surviving (e3, e19) gives checkBase6 e3 e19 = true
  have hm0_bound : 3 ^ e3 * 77 * 19 ^ e19 * 163 * 167 * 173 * 179 < LIMIT := by
    have hle : 3 ^ e3 * 77 * 19 ^ e19 * 163 * 167 * 173 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow))
        (le_trans hp3_173 hp3_le_pow)) (le_trans hp4_179 hp4_le_pow)
    omega
  have hckB : checkBase6 e3 e19 = true := by
    rcases he3_valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he19_valid with rfl | rfl | rfl
    · exact delta6_c1_ok.1
    · exact delta6_c2_ok
    · exact delta6_c1_ok.2
    · exact delta6_c3_ok.1
    · exact delta6_c3_ok.2
    · exact delta6_c4_ok.1
    · exact delta6_c4_ok.2
    · exact delta6_c5_ok.1
    · exact delta6_c5_ok.2
    · exact delta6_c6_ok.1
    · exact delta6_c6_ok.2.1
    · exact delta6_c6_ok.2.2
    · exact delta6_c7_ok.1
    · exact delta6_c7_ok.2.1
    · exfalso; norm_num [LIMIT] at hm0_bound
    · exact delta6_c7_ok.2.2.1
    · exact delta6_c7_ok.2.2.2.1
    · exfalso; norm_num [LIMIT] at hm0_bound
    · exact delta6_c7_ok.2.2.2.2.1
    · exfalso; norm_num [LIMIT] at hm0_bound
    · exfalso; norm_num [LIMIT] at hm0_bound
    · exact delta6_c7_ok.2.2.2.2.2.1
    · exfalso; norm_num [LIMIT] at hm0_bound
    · exfalso; norm_num [LIMIT] at hm0_bound
    · exact delta6_c7_ok.2.2.2.2.2.2
    · exfalso; norm_num [LIMIT] at hm0_bound
    · exfalso; norm_num [LIMIT] at hm0_bound
  set m0 := 3 ^ e3 * 77 * 19 ^ e19
  set m1 := m0 * p1 ^ a1
  set m2 := m1 * p2 ^ a2
  set m3 := m2 * p3 ^ a3
  have hn_eq : n = m3 * p4 ^ a4 := hn_def
  -- Proper divisor deficiency for m1, m2, m3
  have hm1_def : s1 < 2 * m1 := by
    have hm1_pos : 0 < m1 := by
      dsimp only [m1, m0]
      have : 0 < 3 ^ e3 := by positivity
      have : 0 < 19 ^ e19 := by positivity
      have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
      positivity
    have hm1_dvd : m1 ∣ n := ⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_def]; dsimp only [m1, m0]; ring⟩
    have hm1_lt : m1 < n := by
      have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) hp2_le_pow
      have hp3_ge1 : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
      have hp4_ge1 : 1 ≤ p4 ^ a4 := Nat.one_le_pow a4 p4 (by omega)
      have hgt1 : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have h12 : 1 < p2 ^ a2 * p3 ^ a3 := lt_of_lt_of_le hp2_gt1 (Nat.le_mul_of_pos_right _ (by omega))
        exact lt_of_lt_of_le h12 (Nat.le_mul_of_pos_right _ (by omega))
      calc m1 = m1 * 1 := (mul_one m1).symm
        _ < m1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hgt1 hm1_pos
        _ = n := by rw [hn_def]; dsimp only [m1, m0]; ring
    have hdef1 : ∑ d ∈ m1.divisors, d < 2 * m1 :=
      sum_divisors_lt_of_deficient hm1_pos (hDef m1 (Nat.mem_properDivisors.mpr ⟨hm1_dvd, hm1_lt⟩))
    have hl_m1 : m1 = ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m1, m0]; simp; ring
    have hl_pr : ∀ x ∈ ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · decide
      · decide
      · dsimp only; decide
      · exact hp1_p
    have hl_pw : ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig_m1 : ∑ d ∈ m1.divisors, d = s1 := by
      rw [hl_m1, sum_divisors_list_prod _ hl_pr hl_pw]
      dsimp only [s1, s0]
      have h7 : sigmaPE 7 1 = 8 := by decide
      have h11 : sigmaPE 11 1 = 12 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h7, h11]
      ring
    rwa [hsig_m1] at hdef1
  have hm2_def : s2 < 2 * m2 := by
    have hm2_pos : 0 < m2 := by
      dsimp only [m2, m1, m0]
      have : 0 < 3 ^ e3 := by positivity
      have : 0 < 19 ^ e19 := by positivity
      have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
      have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
      positivity
    have hm2_dvd : m2 ∣ n := ⟨p3 ^ a3 * p4 ^ a4, by rw [hn_def]; dsimp only [m2, m1, m0]; ring⟩
    have hm2_lt : m2 < n := by
      have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) hp3_le_pow
      have hp4_ge1 : 1 ≤ p4 ^ a4 := Nat.one_le_pow a4 p4 (by omega)
      have hgt1 : 1 < p3 ^ a3 * p4 ^ a4 :=
        lt_of_lt_of_le hp3_gt1 (Nat.le_mul_of_pos_right _ (by omega))
      calc m2 = m2 * 1 := (mul_one m2).symm
        _ < m2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hgt1 hm2_pos
        _ = n := by rw [hn_def]; dsimp only [m2, m1, m0]; ring
    have hdef2 : ∑ d ∈ m2.divisors, d < 2 * m2 :=
      sum_divisors_lt_of_deficient hm2_pos (hDef m2 (Nat.mem_properDivisors.mpr ⟨hm2_dvd, hm2_lt⟩))
    have hl_m2 : m2 = ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1), (p2, a2)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m2, m1, m0]; simp; ring
    have hl_pr : ∀ x ∈ ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1), (p2, a2)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · decide
      · decide
      · dsimp only; decide
      · exact hp1_p
      · exact hp2_p
    have hl_pw : ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1), (p2, a2)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig_m2 : ∑ d ∈ m2.divisors, d = s2 := by
      rw [hl_m2, sum_divisors_list_prod _ hl_pr hl_pw]
      dsimp only [s2, s1, s0]
      have h7 : sigmaPE 7 1 = 8 := by decide
      have h11 : sigmaPE 11 1 = 12 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h7, h11]
      ring
    rwa [hsig_m2] at hdef2
  have hm3_def : s3 < 2 * m3 := by
    have hm3_pos : 0 < m3 := by
      dsimp only [m3, m2, m1, m0]
      have : 0 < 3 ^ e3 := by positivity
      have : 0 < 19 ^ e19 := by positivity
      have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
      have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
      have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
      positivity
    have hm3_dvd : m3 ∣ n := ⟨p4 ^ a4, hn_eq⟩
    have hm3_lt : m3 < n := by
      have hgt1 : 1 < p4 ^ a4 := lt_of_lt_of_le (by omega) hp4_le_pow
      calc m3 = m3 * 1 := (mul_one m3).symm
        _ < m3 * p4 ^ a4 := Nat.mul_lt_mul_of_pos_left hgt1 hm3_pos
        _ = n := hn_eq.symm
    have hdef3 : ∑ d ∈ m3.divisors, d < 2 * m3 :=
      sum_divisors_lt_of_deficient hm3_pos (hDef m3 (Nat.mem_properDivisors.mpr ⟨hm3_dvd, hm3_lt⟩))
    have hl_m3 : m3 = ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1), (p2, a2), (p3, a3)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m3, m2, m1, m0]; simp; ring
    have hl_pr : ∀ x ∈ ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1), (p2, a2), (p3, a3)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · decide
      · decide
      · dsimp only; decide
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
    have hl_pw : ([(3, e3), (7, 1), (11, 1), (19, e19), (p1, a1), (p2, a2), (p3, a3)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig_m3 : ∑ d ∈ m3.divisors, d = s3 := by
      rw [hl_m3, sum_divisors_list_prod _ hl_pr hl_pw]
      dsimp only [s3, s2, s1, s0]
      have h7 : sigmaPE 7 1 = 8 := by decide
      have h11 : sigmaPE 11 1 = 12 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h7, h11]
      ring
    rwa [hsig_m3] at hdef3
  -- Size inequalities at m1, m2, m3
  have hlim1 : m1 * (p1 + 2) * (p1 + 4) * (p1 + 6) < LIMIT := by
    have hle : m1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (le_trans hp12 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    omega
  have hlim2 : m2 * (p2 + 2) * (p2 + 4) < LIMIT := by
    have hle : m2 * (p2 + 2) * (p2 + 4) ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (le_trans hp23 hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    omega
  have hlim2_p3 : m2 * p3 * (p3 + 2) < LIMIT := by
    have hle : m2 * p3 * (p3 + 2) ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp3_le_pow) (le_trans hp34 hp4_le_pow)
    omega
  have hlim3 : m3 * (p3 + 2) < LIMIT := by
    have hle : m3 * (p3 + 2) ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul_left m3 (le_trans hp34 hp4_le_pow)
    omega
  -- Abundancy inequalities at m1, m2, m3
  have hs4_gt : 2 * n < s4 := by rw [← hs4_eq]; omega
  have hab1 : 2 * m1 * (p1 + 1) * (p1 + 3) * (p1 + 5) < s1 * (p1 + 2) * (p1 + 4) * (p1 + 6) := by
    have hu2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := p1 + 2) (by omega) hp12 a2
    have hu3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := p1 + 4) (by omega) (by omega) a3
    have hu4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := p1 + 6) (by omega) (by omega) a4
    have hsub2 : p1 + 2 - 1 = p1 + 1 := by omega
    have hsub3 : p1 + 4 - 1 = p1 + 3 := by omega
    have hsub4 : p1 + 6 - 1 = p1 + 5 := by omega
    rw [hsub2] at hu2; rw [hsub3] at hu3; rw [hsub4] at hu4
    have hprod : (sigmaPE p2 a2 * (p1 + 1)) * (sigmaPE p3 a3 * (p1 + 3)) * (sigmaPE p4 a4 * (p1 + 5)) <
        (p2 ^ a2 * (p1 + 2)) * (p3 ^ a3 * (p1 + 4)) * (p4 ^ a4 * (p1 + 6)) :=
      Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hu2 (le_of_lt hu3) (by positivity))
        (le_of_lt hu4) (by positivity)
    have hpos_s1 : 0 < s1 := by
      dsimp only [s1, s0]
      have := sigmaPE_pos 3 e3; have := sigmaPE_pos 19 e19; have := sigmaPE_pos p1 a1
      positivity
    have hmul : (2 * m1 * (p1 + 1) * (p1 + 3) * (p1 + 5)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        (s1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      calc (2 * m1 * (p1 + 1) * (p1 + 3) * (p1 + 5)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
          = (2 * n) * ((p1 + 1) * (p1 + 3) * (p1 + 5)) := by rw [hn_def]; dsimp only [m1, m0]; ring
        _ < s4 * ((p1 + 1) * (p1 + 3) * (p1 + 5)) := Nat.mul_lt_mul_of_pos_right hs4_gt (by positivity)
        _ = s1 * ((sigmaPE p2 a2 * (p1 + 1)) * (sigmaPE p3 a3 * (p1 + 3)) * (sigmaPE p4 a4 * (p1 + 5))) := by
            dsimp only [s4, s3, s2]; ring
        _ < s1 * ((p2 ^ a2 * (p1 + 2)) * (p3 ^ a3 * (p1 + 4)) * (p4 ^ a4 * (p1 + 6))) :=
            Nat.mul_lt_mul_of_pos_left hprod hpos_s1
        _ = (s1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hab2 : 2 * m2 * (p2 + 1) * (p2 + 3) < s2 * (p2 + 2) * (p2 + 4) := by
    have hu3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := p2 + 2) (by omega) hp23 a3
    have hu4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := p2 + 4) (by omega) (by omega) a4
    have hsub3 : p2 + 2 - 1 = p2 + 1 := by omega
    have hsub4 : p2 + 4 - 1 = p2 + 3 := by omega
    rw [hsub3] at hu3; rw [hsub4] at hu4
    have hprod : (sigmaPE p3 a3 * (p2 + 1)) * (sigmaPE p4 a4 * (p2 + 3)) <
        (p3 ^ a3 * (p2 + 2)) * (p4 ^ a4 * (p2 + 4)) :=
      Nat.mul_lt_mul_of_lt_of_le hu3 (le_of_lt hu4) (by positivity)
    have hpos_s2 : 0 < s2 := by
      dsimp only [s2, s1, s0]
      have := sigmaPE_pos 3 e3; have := sigmaPE_pos 19 e19
      have := sigmaPE_pos p1 a1; have := sigmaPE_pos p2 a2
      positivity
    have hmul : (2 * m2 * (p2 + 1) * (p2 + 3)) * (p3 ^ a3 * p4 ^ a4) <
        (s2 * (p2 + 2) * (p2 + 4)) * (p3 ^ a3 * p4 ^ a4) := by
      calc (2 * m2 * (p2 + 1) * (p2 + 3)) * (p3 ^ a3 * p4 ^ a4)
          = (2 * n) * ((p2 + 1) * (p2 + 3)) := by rw [hn_def]; dsimp only [m2, m1, m0]; ring
        _ < s4 * ((p2 + 1) * (p2 + 3)) := Nat.mul_lt_mul_of_pos_right hs4_gt (by positivity)
        _ = s2 * ((sigmaPE p3 a3 * (p2 + 1)) * (sigmaPE p4 a4 * (p2 + 3))) := by dsimp only [s4, s3]; ring
        _ < s2 * ((p3 ^ a3 * (p2 + 2)) * (p4 ^ a4 * (p2 + 4))) := Nat.mul_lt_mul_of_pos_left hprod hpos_s2
        _ = (s2 * (p2 + 2) * (p2 + 4)) * (p3 ^ a3 * p4 ^ a4) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hab2_p3 : 2 * m2 * (p3 - 1) * (p3 + 1) < s2 * p3 * (p3 + 2) := by
    have hu3 := sigmaPE_mul_sub_lt (p := p3) (by omega) a3
    have hu4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := p3 + 2) (by omega) hp34 a4
    have hsub4 : p3 + 2 - 1 = p3 + 1 := by omega
    rw [hsub4] at hu4
    have hprod : (sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p3 + 1)) <
        (p3 ^ a3 * p3) * (p4 ^ a4 * (p3 + 2)) :=
      Nat.mul_lt_mul_of_lt_of_le hu3 (le_of_lt hu4) (by positivity)
    have hpos_s2 : 0 < s2 := by
      dsimp only [s2, s1, s0]
      have := sigmaPE_pos 3 e3; have := sigmaPE_pos 19 e19
      have := sigmaPE_pos p1 a1; have := sigmaPE_pos p2 a2
      positivity
    have hmul : (2 * m2 * (p3 - 1) * (p3 + 1)) * (p3 ^ a3 * p4 ^ a4) <
        (s2 * p3 * (p3 + 2)) * (p3 ^ a3 * p4 ^ a4) := by
      calc (2 * m2 * (p3 - 1) * (p3 + 1)) * (p3 ^ a3 * p4 ^ a4)
          = (2 * n) * ((p3 - 1) * (p3 + 1)) := by rw [hn_def]; dsimp only [m2, m1, m0]; ring
        _ < s4 * ((p3 - 1) * (p3 + 1)) := Nat.mul_lt_mul_of_pos_right hs4_gt (Nat.mul_pos (by omega) (by omega))
        _ = s2 * ((sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p3 + 1))) := by dsimp only [s4, s3]; ring
        _ < s2 * ((p3 ^ a3 * p3) * (p4 ^ a4 * (p3 + 2))) := Nat.mul_lt_mul_of_pos_left hprod hpos_s2
        _ = (s2 * p3 * (p3 + 2)) * (p3 ^ a3 * p4 ^ a4) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hab3 : 2 * m3 * (p3 + 1) < s3 * (p3 + 2) := by
    have hu4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := p3 + 2) (by omega) hp34 a4
    have hsub4 : p3 + 2 - 1 = p3 + 1 := by omega
    rw [hsub4] at hu4
    have hpos_s3 : 0 < s3 := by
      dsimp only [s3, s2, s1, s0]
      have := sigmaPE_pos 3 e3; have := sigmaPE_pos 19 e19
      have := sigmaPE_pos p1 a1; have := sigmaPE_pos p2 a2; have := sigmaPE_pos p3 a3
      positivity
    have hmul : (2 * m3 * (p3 + 1)) * p4 ^ a4 < (s3 * (p3 + 2)) * p4 ^ a4 := by
      calc (2 * m3 * (p3 + 1)) * p4 ^ a4
          = (2 * n) * (p3 + 1) := by rw [hn_eq]; ring
        _ < s4 * (p3 + 1) := Nat.mul_lt_mul_of_pos_right hs4_gt (by omega)
        _ = s3 * (sigmaPE p4 a4 * (p3 + 1)) := by dsimp only [s4]; ring
        _ < s3 * (p4 ^ a4 * (p3 + 2)) := Nat.mul_lt_mul_of_pos_left hu4 hpos_s3
        _ = (s3 * (p3 + 2)) * p4 ^ a4 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Upper bound p3 <= (348 * s2) / (173 * D2)
  set D2 := 2 * m2 - s2
  have hD2_pos : 0 < D2 := by dsimp only [D2]; omega
  have hm2_le_s2 : m2 ≤ s2 := by
    dsimp only [m2, m1, m0, s2, s1, s0]
    have h3 : 3 ^ e3 ≤ sigmaPE 3 e3 := sigmaPE_ge_pow 3 e3
    have h77 : 77 ≤ 96 := by decide
    have h19 : 19 ^ e19 ≤ sigmaPE 19 e19 := sigmaPE_ge_pow 19 e19
    have hp1_s : p1 ^ a1 ≤ sigmaPE p1 a1 := sigmaPE_ge_pow p1 a1
    have hp2_s : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h77) h19) hp1_s) hp2_s
  have hp3_le_hi : p3 ≤ (348 * s2) / (173 * D2) := by
    have hquad : D2 * (p3 * p3) < 2 * s2 * p3 + 2 * m2 := by
      have hmul_sub : (p3 - 1) * (p3 + 1) + 1 = p3 * p3 := by
        obtain ⟨q3, hq3⟩ : ∃ q3, p3 = q3 + 1 := ⟨p3 - 1, by omega⟩
        rw [hq3]; simp only [Nat.add_sub_cancel]; ring
      have hLHS : 2 * m2 * (p3 * p3) = 2 * m2 * (p3 - 1) * (p3 + 1) + 2 * m2 := by
        calc 2 * m2 * (p3 * p3) = 2 * m2 * ((p3 - 1) * (p3 + 1) + 1) := by rw [hmul_sub]
          _ = 2 * m2 * (p3 - 1) * (p3 + 1) + 2 * m2 := by ring
      have hRHS : s2 * p3 * (p3 + 2) = s2 * (p3 * p3) + 2 * s2 * p3 := by ring
      have hD : D2 * (p3 * p3) + s2 * (p3 * p3) = 2 * m2 * (p3 * p3) := by
        rw [← add_mul, show D2 + s2 = 2 * m2 by dsimp only [D2]; omega]
      omega
    have hlin : (173 * D2 * p3) * p3 < (348 * s2) * p3 := by
      have h1 : 173 * (D2 * (p3 * p3)) < 173 * (2 * s2 * p3 + 2 * m2) :=
        Nat.mul_lt_mul_of_pos_left hquad (by decide)
      have h2 : 173 * (2 * s2 * p3 + 2 * m2) ≤ 348 * s2 * p3 := by
        have hm2_2 : 2 * 173 * m2 ≤ 2 * s2 * p3 := by
          calc 2 * 173 * m2 ≤ 2 * 173 * s2 := Nat.mul_le_mul_left _ hm2_le_s2
            _ = 2 * s2 * 173 := by ring
            _ ≤ 2 * s2 * p3 := Nat.mul_le_mul_left _ hp3_173
        clear * - hm2_2; linarith
      calc (173 * D2 * p3) * p3 = 173 * (D2 * (p3 * p3)) := by ring
        _ < 173 * (2 * s2 * p3 + 2 * m2) := h1
        _ ≤ 348 * s2 * p3 := h2
    have hlt : 173 * D2 * p3 < 348 * s2 := Nat.lt_of_mul_lt_mul_right hlin
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (le_of_lt (by clear * - hlt; rw [mul_comm]; exact hlt))
  -- Extract checkLeaf6 m3 s3 p3 = true from hckB
  have hp1_mem : p1 ∈ primesP1 := mem_primesP1 hp1_p hp1_163 hp1_lt
  have hp2_mem : p2 ∈ primesP2 := mem_primesP2 hp2_p hp2_167 hp2_lt
  have hck1 : checkP1A1 m0 s0 p1 a1 = true := by
    unfold checkBase6 at hckB
    exact List.all_eq_true.mp (List.all_eq_true.mp hckB p1 hp1_mem) a1 ha1_mem
  unfold checkP1A1 at hck1
  dsimp only at hck1
  rw [if_neg (by dsimp only [m1] at hlim1; clear * - hlim1; omega), if_neg (by rw [hbad1]; decide)] at hck1
  have hcond1 : (!(decide (s1 < 2 * m1)) ||
      !(decide (2 * m1 * (p1 + 1) * (p1 + 3) * (p1 + 5) < s1 * (p1 + 2) * (p1 + 4) * (p1 + 6)))) = false := by
    rw [decide_eq_true hm1_def, decide_eq_true hab1]; rfl
  rw [if_neg (by rw [hcond1]; decide)] at hck1
  have hck2_all := List.all_eq_true.mp hck1 p2 hp2_mem
  rw [if_neg (by clear * - hp12; omega)] at hck2_all
  have hck2 : checkP2A2 m1 s1 p2 a2 = true := List.all_eq_true.mp hck2_all a2 ha2_mem
  unfold checkP2A2 at hck2
  dsimp only at hck2
  rw [if_neg (by dsimp only [m2] at hlim2; clear * - hlim2; omega), if_neg (by rw [hbad2]; decide)] at hck2
  have hcond2 : (!(decide (s2 < 2 * m2)) ||
      !(decide (2 * m2 * (p2 + 1) * (p2 + 3) < s2 * (p2 + 2) * (p2 + 4)))) = false := by
    rw [decide_eq_true hm2_def, decide_eq_true hab2]; rfl
  rw [if_neg (by rw [hcond2]; decide)] at hck2
  set p3_hi := (348 * s2) / (173 * D2)
  have hp3_hi_ge : ¬ p3_hi < p2 + 2 := by clear * - hp23 hp3_le_hi; omega
  rw [if_neg hp3_hi_ge] at hck2
  have hdiff_even : 2 ∣ p3 - (p2 + 2) := by
    rcases hp2_odd with ⟨u, hu⟩
    rcases hp3_odd with ⟨v, hv⟩
    exact ⟨v - u - 1, by omega⟩
  set k := (p3 - (p2 + 2)) / 2
  have hp3_eq_k : p2 + 2 + 2 * k = p3 := by dsimp only [k]; omega
  have hk_lt : k < 0 + ((p3_hi - (p2 + 2)) / 2 + 1) := by dsimp only [k]; omega
  have hck_p3 : checkP3At m2 s2 p3 = true := by
    have h := checkP3Range_sound 12 0 ((p3_hi - (p2 + 2)) / 2 + 1) k hck2 (Nat.zero_le k) hk_lt
      (by rw [hp3_eq_k]; exact hlim2_p3)
    rwa [hp3_eq_k] at h
  unfold checkP3At at hck_p3
  have hck_a3 := List.all_eq_true.mp hck_p3 a3 ha3_mem
  dsimp only at hck_a3
  rw [if_neg (by dsimp only [m3] at hlim3; clear * - hlim3; omega), if_neg (by rw [hbad3]; decide)] at hck_a3
  exact leaf6_no_sol hck_a3 hm3_def hab3 hp34 ha4_pos ha4_le3 (by rw [← hn_eq]; exact hn_lt)
    (by dsimp only [s4] at heq_sig; rw [← hn_def, hn_eq] at heq_sig; exact heq_sig)

/- ### Part 5: Pure symbolic lifting for all `Δ ≥ 30` (zero splits, zero tables) -/

private lemma big_delta_cov
    {e3 e19 a1 a2 a3 a4 p1 p2 p3 p4 n Delta : ℕ}
    (he3_lo : 4 ≤ e3) (he19_lo : 1 ≤ e19)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3) (ha4_pos : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_163 : 163 ≤ p1) (hp2_167 : 167 ≤ p2) (hp3_173 : 173 ≤ p3) (hp4_179 : 179 ≤ p4)
    (hp1_lt : p1 < 307) (hp2_lt : p2 < 435)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_def : n = 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT)
    (hDelta_ge : 30 ≤ Delta)
    (hDelta_ratio : 47 * Delta < n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Delta := by
  have h3_4_le : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_lo
  have h19_le : 19 ≤ 19 ^ e19 := by
    calc 19 = 19 ^ 1 := (pow_one 19).symm
      _ ≤ 19 ^ e19 := Nat.pow_le_pow_right (by omega) he19_lo
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by
    calc p4 = p4 ^ 1 := (pow_one p4).symm
      _ ≤ p4 ^ a4 := Nat.pow_le_pow_right (by omega) ha4_pos
  -- Uniform size bounds on p3 and p4 from n < 10^21
  have hp3_lt : p3 < 556780 := by
    by_contra hge
    have hle : 3 ^ 4 * 77 * 19 * 163 * 167 * 556780 * 556780 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 77 h3_4_le) h19_le)
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    have hbig : LIMIT ≤ 3 ^ 4 * 77 * 19 * 163 * 167 * 556780 * 556780 := by norm_num [LIMIT]
    omega
  have hp4_lt : p4 < 1791927673 := by
    by_contra hge
    have hle : 3 ^ 4 * 77 * 19 * 163 * 167 * 173 * 1791927673 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 77 h3_4_le) h19_le)
        (le_trans hp1_163 hp1_le_pow)) (le_trans hp2_167 hp2_le_pow))
        (le_trans hp3_173 hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    have hbig : LIMIT ≤ 3 ^ 4 * 77 * 19 * 163 * 167 * 173 * 1791927673 := by norm_num [LIMIT]
    omega
  -- Inductive base A0 for 3^e3 * 77
  obtain ⟨k3, hk3⟩ := Nat.exists_eq_add_of_le he3_lo
  obtain ⟨A0, hA0_div, _, hA0_66, hA0_5379, hA0_cov⟩ := base_cover_three_pow k3
  rw [← hk3] at hA0_div hA0_66
  -- Step 1: lift by 19^e19
  have hndvd_A0_19 : ∀ d ∈ A0, ¬ 19 ∣ d := by
    intro d hd h19d
    have h1 := dvd_trans h19d (hA0_div d hd).1
    have hcop : Nat.Coprime 19 (3 ^ e3 * 77) :=
      ((by decide : Nat.Coprime 19 3).pow_right e3).mul_right (by decide)
    exact absurd (Nat.dvd_gcd (dvd_refl 19) h1) (by rw [hcop.gcd_eq_one]; decide)
  obtain ⟨A1, hA1_mem, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (A := A0) (L := 27) (p := 19) (by decide) (by decide)
      hndvd_A0_19 (by clear * - hA0_5379; omega) hA0_cov e19
  have hsig19_ge : 20 ≤ sigmaPE 19 e19 := sigmaPE_ge_add_one he19_lo
  have hSA1_ge : 107580 ≤ ∑ d ∈ A1, d := by
    rw [hA1_sum]; exact le_trans (by decide) (Nat.mul_le_mul hA0_5379 hsig19_ge)
  -- Step 2: lift by p1^a1
  have hcop_base : ∀ q : ℕ, q.Prime → 163 ≤ q → q.Coprime (3 ^ e3 * 77) := by
    intro q hqp hq163
    have hc3 : q.Coprime 3 := (hqp.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    have hc7 : q.Coprime 7 := (hqp.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    have hc11 : q.Coprime 11 := (hqp.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    have : (77 : ℕ) = 7 * 11 := by decide
    rw [this]; exact (hc3.pow_right e3).mul_right (hc7.mul_right hc11)
  have hndvd_A1_p1 : ∀ d ∈ A1, ¬ p1 ∣ d := by
    intro d hd hp1d
    rcases hA1_mem d hd with ⟨x, hx, j, _, rfl⟩
    rcases hp1_p.dvd_mul.mp hp1d with hxp1 | hjp1
    · have h1 := dvd_trans hxp1 (hA0_div x hx).1
      have hcop := hcop_base p1 hp1_p hp1_163
      exact absurd (Nat.dvd_gcd (dvd_refl p1) h1) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
    · have hle := Nat.le_of_dvd (by decide) (hp1_p.dvd_of_dvd_pow hjp1); omega
  obtain ⟨A2, hA2_mem, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (A := A1) (L := 27) (p := p1) (by decide) (by omega)
      hndvd_A1_p1 (by clear * - hp1_lt hSA1_ge; omega) (by rw [hA1_sum]; exact hA1_cov) a1
  have hsig1_ge : 164 ≤ sigmaPE p1 a1 := le_trans (by omega) (sigmaPE_ge_add_one ha1_pos)
  have hSA2_ge : 17643120 ≤ ∑ d ∈ A2, d := by
    rw [hA2_sum]; exact le_trans (by norm_num) (Nat.mul_le_mul hSA1_ge hsig1_ge)
  -- Step 3: lift by p2^a2
  have hndvd_A2_p2 : ∀ d ∈ A2, ¬ p2 ∣ d := by
    intro d hd hp2d
    rcases hA2_mem d hd with ⟨y, hy, k, _, rfl⟩
    rcases hp2_p.dvd_mul.mp hp2d with hyp2 | hkp2
    · rcases hA1_mem y hy with ⟨x, hx, j, _, rfl⟩
      rcases hp2_p.dvd_mul.mp hyp2 with hxp2 | hjp2
      · have h1 := dvd_trans hxp2 (hA0_div x hx).1
        have hcop := hcop_base p2 hp2_p (by omega)
        exact absurd (Nat.dvd_gcd (dvd_refl p2) h1) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
      · have hle := Nat.le_of_dvd (by decide) (hp2_p.dvd_of_dvd_pow hjp2); omega
    · have hle := Nat.le_of_dvd (by omega) (hp2_p.dvd_of_dvd_pow hkp2); omega
  obtain ⟨A3, hA3_mem, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (A := A2) (L := 27) (p := p2) (by decide) (by omega)
      hndvd_A2_p2 (by clear * - hp2_lt hSA2_ge; omega) (by rw [hA2_sum]; exact hA2_cov) a2
  have hsig2_ge : 168 ≤ sigmaPE p2 a2 := le_trans (by omega) (sigmaPE_ge_add_one ha2_pos)
  have hSA3_ge : 2964044160 ≤ ∑ d ∈ A3, d := by
    rw [hA3_sum]; exact le_trans (by norm_num) (Nat.mul_le_mul hSA2_ge hsig2_ge)
  -- Step 4: lift by p3^a3
  have hndvd_A3_p3 : ∀ d ∈ A3, ¬ p3 ∣ d := by
    intro d hd hp3d
    rcases hA3_mem d hd with ⟨z, hz, m, _, rfl⟩
    rcases hp3_p.dvd_mul.mp hp3d with hzp3 | hmp3
    · rcases hA2_mem z hz with ⟨y, hy, k, _, rfl⟩
      rcases hp3_p.dvd_mul.mp hzp3 with hyp3 | hkp3
      · rcases hA1_mem y hy with ⟨x, hx, j, _, rfl⟩
        rcases hp3_p.dvd_mul.mp hyp3 with hxp3 | hjp3
        · have h1 := dvd_trans hxp3 (hA0_div x hx).1
          have hcop := hcop_base p3 hp3_p (by omega)
          exact absurd (Nat.dvd_gcd (dvd_refl p3) h1) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
        · have hle := Nat.le_of_dvd (by decide) (hp3_p.dvd_of_dvd_pow hjp3); omega
      · have hle := Nat.le_of_dvd (by omega) (hp3_p.dvd_of_dvd_pow hkp3); omega
    · have hle := Nat.le_of_dvd (by omega) (hp3_p.dvd_of_dvd_pow hmp3); omega
  obtain ⟨A4, hA4_mem, hA4_sum, hA4_cov⟩ :=
    cover_mul_prime_pow_sym (A := A3) (L := 27) (p := p3) (by decide) (by omega)
      hndvd_A3_p3 (by clear * - hp3_lt hSA3_ge; omega) (by rw [hA3_sum]; exact hA3_cov) a3
  have hsig3_ge : 174 ≤ sigmaPE p3 a3 := le_trans (by omega) (sigmaPE_ge_add_one ha3_pos)
  have hSA4_ge : 515743683840 ≤ ∑ d ∈ A4, d := by
    rw [hA4_sum]; exact le_trans (by norm_num) (Nat.mul_le_mul hSA3_ge hsig3_ge)
  -- Step 5: lift by p4^a4
  have hndvd_A4_p4 : ∀ d ∈ A4, ¬ p4 ∣ d := by
    intro d hd hp4d
    rcases hA4_mem d hd with ⟨w, hw, r, _, rfl⟩
    rcases hp4_p.dvd_mul.mp hp4d with hwp4 | hrp4
    · rcases hA3_mem w hw with ⟨z, hz, m, _, rfl⟩
      rcases hp4_p.dvd_mul.mp hwp4 with hzp4 | hmp4
      · rcases hA2_mem z hz with ⟨y, hy, k, _, rfl⟩
        rcases hp4_p.dvd_mul.mp hzp4 with hyp4 | hkp4
        · rcases hA1_mem y hy with ⟨x, hx, j, _, rfl⟩
          rcases hp4_p.dvd_mul.mp hyp4 with hxp4 | hjp4
          · have h1 := dvd_trans hxp4 (hA0_div x hx).1
            have hcop := hcop_base p4 hp4_p (by omega)
            exact absurd (Nat.dvd_gcd (dvd_refl p4) h1) (by rw [hcop.gcd_eq_one]; intro h; have := Nat.le_of_dvd (by decide) h; omega)
          · have hle := Nat.le_of_dvd (by decide) (hp4_p.dvd_of_dvd_pow hjp4); omega
        · have hle := Nat.le_of_dvd (by omega) (hp4_p.dvd_of_dvd_pow hkp4); omega
      · have hle := Nat.le_of_dvd (by omega) (hp4_p.dvd_of_dvd_pow hmp4); omega
    · have hle := Nat.le_of_dvd (by omega) (hp4_p.dvd_of_dvd_pow hrp4); omega
  obtain ⟨A5, hA5_mem, hA5_sum, hA5_cov⟩ :=
    cover_mul_prime_pow_sym (A := A4) (L := 27) (p := p4) (by decide) (by omega)
      hndvd_A4_p4 (by clear * - hp4_lt hSA4_ge; omega) (by rw [hA4_sum]; exact hA4_cov) a4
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
    · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow 19 hj)) (Nat.pow_dvd_pow p1 hk))
        (Nat.pow_dvd_pow p2 hm)) (Nat.pow_dvd_pow p3 hr)) (Nat.pow_dvd_pow p4 ht)
    · have hpos : 0 < 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have : 0 < 19 ^ e19 := by positivity
        have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
        have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
        have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
        have : 0 < p4 ^ a4 := Nat.pow_pos (by omega)
        positivity
      have hpow_le : 19 ^ j * p1 ^ k * p2 ^ m * p3 ^ r * p4 ^ t ≤
          19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) hj) (Nat.pow_le_pow_right (by omega) hk))
          (Nat.pow_le_pow_right (by omega) hm)) (Nat.pow_le_pow_right (by omega) hr))
          (Nat.pow_le_pow_right (by omega) ht)
      calc x * 19 ^ j * p1 ^ k * p2 ^ m * p3 ^ r * p4 ^ t
          = x * (19 ^ j * p1 ^ k * p2 ^ m * p3 ^ r * p4 ^ t) := by ring
        _ ≤ x * (19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left x hpow_le
        _ < (3 ^ e3 * 77) * (19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
            Nat.mul_lt_mul_of_pos_right hx_lt hpos
        _ = 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hS5_ge : n ≤ 2 * (∑ d ∈ A5, d) := by
    have hsum_eq : ∑ d ∈ A5, d =
        (∑ d ∈ A0, d) * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [hA5_sum, hA4_sum, hA3_sum, hA2_sum, hA1_sum]
    rw [hn_def, hsum_eq]
    have hbase : 3 ^ e3 * 77 ≤ 2 * (∑ d ∈ A0, d) := by linarith [hA0_66]
    have h19 := sigmaPE_ge_pow 19 e19
    have h1 := sigmaPE_ge_pow p1 a1
    have h2 := sigmaPE_ge_pow p2 a2
    have h3 := sigmaPE_ge_pow p3 a3
    have h4 := sigmaPE_ge_pow p4 a4
    calc 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
        = (3 ^ e3 * 77) * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
      _ ≤ (2 * (∑ d ∈ A0, d)) * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase h19) h1) h2) h3) h4
      _ = 2 * ((∑ d ∈ A0, d) * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
  have hDelta_le : Delta ≤ (∑ d ∈ A5, d) - 27 := by
    have hSA5_big : 515743683840 ≤ ∑ d ∈ A5, d := by
      rw [hA5_sum]; exact le_trans hSA4_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p4 a4))
    omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Delta (by omega) (by rw [← hA5_sum]; exact hDelta_le)
  exact ⟨T, Finset.Subset.trans hT_sub hA5_sub, hT_sum⟩

/- ### Part 6: Main box-closure theorem -/

private theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ ⟨hpr_all, hpw_all⟩ n hn_lt hWeird hDef
  -- Unpack fixed prefix xs = [(3,e3), (7,1), (11,1), (19,e19)]
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨q3, e3⟩, xs1, h3, hslots1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots1 with ⟨⟨q7, e7⟩, xs2, h7, hslots2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots2 with ⟨⟨q11, e11⟩, xs3, h11, hslots3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots3 with ⟨⟨q19, e19⟩, xs4, h19, hslots4, rfl⟩
  have hxs4 : xs4 = [] := List.forall₂_nil_left_iff.mp hslots4
  subst hxs4
  rcases h3 with ⟨_, hq3, he3_lo, _⟩
  rcases h7 with ⟨_, hq7, _, he7⟩
  rcases h11 with ⟨_, hq11, _, he11⟩
  rcases h19 with ⟨_, hq19, he19_lo, _⟩
  dsimp only at hq3 he3_lo hq7 he7 hq11 he11 hq19 he19_lo
  have hq3' : q3 = 3 := hq3.symm; subst hq3'
  have hq7' : q7 = 7 := hq7.symm; subst hq7'
  have he7' : e7 = 1 := (he7 rfl).symm; subst he7'
  have hq11' : q11 = 11 := hq11.symm; subst hq11'
  have he11' : e11 = 1 := (he11 rfl).symm; subst he11'
  have hq19' : q19 = 19 := hq19.symm; subst hq19'
  -- Unpack 4-prime tail ys = [(p1,a1), (p2,a2), (p3,a3), (p4,a4)]
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_ge159, _, hp1_p, hp1_odd, ha1_pos,
    hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos,
    hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩
  -- First admissible tail (163, 167, 173, 179)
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
  have hp4_179 : 179 ≤ p4 := by
    by_contra hlt
    have : 175 ≤ p4 := by omega
    have : p4 < 179 := by omega
    interval_cases p4 <;> exact absurd hp4_p (by norm_num)
  -- Express n and sigma(n)
  have hn_list : n = (([(3, e3), (7, 1), (11, 1), (19, e19)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_def : n = 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    rw [hn_list]; simp; ring
  have hsig_n : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 96 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [hn_list, sum_divisors_list_prod _ hpr_all hpw_all]
    have h7 : sigmaPE 7 1 = 8 := by decide
    have h11 : sigmaPE 11 1 = 12 := by decide
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, h7, h11]
    ring
  have hn_pos : 0 < n := by
    rw [hn_def]
    have : 0 < 3 ^ e3 := by positivity
    have : 0 < 19 ^ e19 := by positivity
    have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
    have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
    have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
    have : 0 < p4 ^ a4 := Nat.pow_pos (by omega)
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := sum_divisors_gt_of_abundant hn_pos hWeird.1
  have hsig_gt : 2 * (3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sigmaPE 3 e3 * 96 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_def, ← hsig_n]; exact hAb_div
  -- Uniform ordered caps p1 < 307, p2 < 435, and global ratio 47 * Delta < n
  have h3_ub : sigmaPE 3 e3 * 2 < 3 ^ e3 * 3 :=
    sigmaPE_mul_sub_lt_of_le (p := 3) (b := 3) (by decide) le_rfl e3
  have h19_ub : sigmaPE 19 e19 * 18 < 19 ^ e19 * 19 :=
    sigmaPE_mul_sub_lt_of_le (p := 19) (b := 19) (by decide) le_rfl e19
  have hp1_lt : p1 < 307 := by
    by_contra hge
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 307) (by decide) (by omega) a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 307) (by decide) (by omega) a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 307) (by decide) (by omega) a3
    have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := 307) (by decide) (by omega) a4
    have hprod : (sigmaPE 3 e3 * 2) * (sigmaPE 19 e19 * 18) *
        (sigmaPE p1 a1 * 306) * (sigmaPE p2 a2 * 306) * (sigmaPE p3 a3 * 306) * (sigmaPE p4 a4 * 306) <
        (3 ^ e3 * 3) * (19 ^ e19 * 19) *
        (p1 ^ a1 * 307) * (p2 ^ a2 * 307) * (p3 ^ a3 * 307) * (p4 ^ a4 * 307) :=
      Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le
              (Nat.mul_lt_mul_of_lt_of_le h3_ub (le_of_lt h19_ub) (by positivity))
              (le_of_lt h1) (by positivity))
            (le_of_lt h2) (by positivity))
          (le_of_lt h3) (by positivity))
        (le_of_lt h4) (by positivity)
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 96)
    have h2' := Nat.mul_lt_mul_of_pos_right hsig_gt (by norm_num : 0 < 2 * 18 * 306 * 306 * 306 * 306)
    have hconst : 96 * 3 * 19 * 307 * 307 * 307 * 307 ≤ 2 * 77 * (2 * 18 * 306 * 306 * 306 * 306) := by norm_num
    have h3' : 2 * (3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (2 * 18 * 306 * 306 * 306 * 306) <
        2 * (3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (2 * 18 * 306 * 306 * 306 * 306) := by
      calc _ < (sigmaPE 3 e3 * 96 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
              (2 * 18 * 306 * 306 * 306 * 306) := h2'
        _ = 96 * ((sigmaPE 3 e3 * 2) * (sigmaPE 19 e19 * 18) *
              (sigmaPE p1 a1 * 306) * (sigmaPE p2 a2 * 306) * (sigmaPE p3 a3 * 306) * (sigmaPE p4 a4 * 306)) := by ring
        _ < 96 * ((3 ^ e3 * 3) * (19 ^ e19 * 19) *
              (p1 ^ a1 * 307) * (p2 ^ a2 * 307) * (p3 ^ a3 * 307) * (p4 ^ a4 * 307)) := h1'
        _ = (96 * 3 * 19 * 307 * 307 * 307 * 307) *
              (3 ^ e3 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
        _ ≤ (2 * 77 * (2 * 18 * 306 * 306 * 306 * 306)) *
              (3 ^ e3 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hconst
        _ = 2 * (3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
              (2 * 18 * 306 * 306 * 306 * 306) := by ring
    exact lt_irrefl _ h3'
  have hp2_lt : p2 < 435 := by
    by_contra hge
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 163) (by decide) hp1_163 a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 435) (by decide) (by omega) a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 435) (by decide) (by omega) a3
    have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := 435) (by decide) (by omega) a4
    have hprod : (sigmaPE 3 e3 * 2) * (sigmaPE 19 e19 * 18) *
        (sigmaPE p1 a1 * 162) * (sigmaPE p2 a2 * 434) * (sigmaPE p3 a3 * 434) * (sigmaPE p4 a4 * 434) <
        (3 ^ e3 * 3) * (19 ^ e19 * 19) *
        (p1 ^ a1 * 163) * (p2 ^ a2 * 435) * (p3 ^ a3 * 435) * (p4 ^ a4 * 435) :=
      Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le
              (Nat.mul_lt_mul_of_lt_of_le h3_ub (le_of_lt h19_ub) (by positivity))
              (le_of_lt h1) (by positivity))
            (le_of_lt h2) (by positivity))
          (le_of_lt h3) (by positivity))
        (le_of_lt h4) (by positivity)
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 96)
    have h2' := Nat.mul_lt_mul_of_pos_right hsig_gt (by norm_num : 0 < 2 * 18 * 162 * 434 * 434 * 434)
    have hconst : 96 * 3 * 19 * 163 * 435 * 435 * 435 ≤ 2 * 77 * (2 * 18 * 162 * 434 * 434 * 434) := by norm_num
    have h3' : 2 * (3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (2 * 18 * 162 * 434 * 434 * 434) <
        2 * (3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (2 * 18 * 162 * 434 * 434 * 434) := by
      calc _ < (sigmaPE 3 e3 * 96 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
              (2 * 18 * 162 * 434 * 434 * 434) := h2'
        _ = 96 * ((sigmaPE 3 e3 * 2) * (sigmaPE 19 e19 * 18) *
              (sigmaPE p1 a1 * 162) * (sigmaPE p2 a2 * 434) * (sigmaPE p3 a3 * 434) * (sigmaPE p4 a4 * 434)) := by ring
        _ < 96 * ((3 ^ e3 * 3) * (19 ^ e19 * 19) *
              (p1 ^ a1 * 163) * (p2 ^ a2 * 435) * (p3 ^ a3 * 435) * (p4 ^ a4 * 435)) := h1'
        _ = (96 * 3 * 19 * 163 * 435 * 435 * 435) *
              (3 ^ e3 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
        _ ≤ (2 * 77 * (2 * 18 * 162 * 434 * 434 * 434)) *
              (3 ^ e3 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hconst
        _ = 2 * (3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
              (2 * 18 * 162 * 434 * 434 * 434) := by ring
    exact lt_irrefl _ h3'
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_ratio : 47 * Delta < n := by
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 163) (by decide) hp1_163 a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 167) (by decide) hp2_167 a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 173) (by decide) hp3_173 a3
    have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := 179) (by decide) hp4_179 a4
    have hprod : (sigmaPE 3 e3 * 2) * (sigmaPE 19 e19 * 18) *
        (sigmaPE p1 a1 * 162) * (sigmaPE p2 a2 * 166) * (sigmaPE p3 a3 * 172) * (sigmaPE p4 a4 * 178) <
        (3 ^ e3 * 3) * (19 ^ e19 * 19) *
        (p1 ^ a1 * 163) * (p2 ^ a2 * 167) * (p3 ^ a3 * 173) * (p4 ^ a4 * 179) :=
      Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le
              (Nat.mul_lt_mul_of_lt_of_le h3_ub (le_of_lt h19_ub) (by positivity))
              (le_of_lt h1) (by positivity))
            (le_of_lt h2) (by positivity))
          (le_of_lt h3) (by positivity))
        (le_of_lt h4) (by positivity)
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 96 * 47)
    have hconst : 96 * 47 * 3 * 19 * 163 * 167 * 173 * 179 ≤ 95 * 77 * (2 * 18 * 162 * 166 * 172 * 178) := by norm_num
    have h47 : (47 * (∑ d ∈ n.divisors, d)) * (2 * 18 * 162 * 166 * 172 * 178) <
        (95 * n) * (2 * 18 * 162 * 166 * 172 * 178) := by
      calc (47 * (∑ d ∈ n.divisors, d)) * (2 * 18 * 162 * 166 * 172 * 178)
          = (96 * 47) * ((sigmaPE 3 e3 * 2) * (sigmaPE 19 e19 * 18) *
              (sigmaPE p1 a1 * 162) * (sigmaPE p2 a2 * 166) * (sigmaPE p3 a3 * 172) * (sigmaPE p4 a4 * 178)) := by
              rw [hsig_n]; ring
        _ < (96 * 47) * ((3 ^ e3 * 3) * (19 ^ e19 * 19) *
              (p1 ^ a1 * 163) * (p2 ^ a2 * 167) * (p3 ^ a3 * 173) * (p4 ^ a4 * 179)) := h1'
        _ = (96 * 47 * 3 * 19 * 163 * 167 * 173 * 179) *
              (3 ^ e3 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
        _ ≤ (95 * 77 * (2 * 18 * 162 * 166 * 172 * 178)) *
              (3 ^ e3 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hconst
        _ = (95 * n) * (2 * 18 * 162 * 166 * 172 * 178) := by rw [hn_def]; ring
    have hlt : 47 * (∑ d ∈ n.divisors, d) < 95 * n := Nat.lt_of_mul_lt_mul_right h47
    dsimp only [Delta]; omega
  -- Exact congruence Delta % 12 = 6
  have hn_odd : Odd n := by
    rw [hn_def]
    exact (((((((by decide : Odd 3).pow).mul (by decide : Odd 77)).mul
      ((by decide : Odd 19).pow)).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow).mul hp4_odd.pow
  have hDelta_mod4 : Delta % 4 = 2 := by
    have h4sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_n]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 4 ∣ 96) _) _) _) _) _) _
    rcases h4sig with ⟨a, ha⟩
    rcases hn_odd with ⟨b, hb⟩
    dsimp only [Delta]; omega
  have hDelta_mod3 : Delta % 3 = 0 := by
    have h3sig : 3 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_n]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 3 ∣ 96) _) _) _) _) _) _
    have h3n : 3 ∣ n := by
      rw [hn_def]
      have h3p : 3 ∣ 3 ^ e3 := dvd_pow_self 3 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3p _) _) _) _) _) _
    rcases h3sig with ⟨a, ha⟩
    rcases h3n with ⟨b, hb⟩
    dsimp only [Delta]; omega
  -- Dispatch: Delta >= 30, Delta = 18, Delta = 6
  by_cases hDelta_big : 30 ≤ Delta
  · obtain ⟨T, hT_sub, hT_sum⟩ :=
      big_delta_cov he3_lo he19_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp4_p hp1_163 hp2_167 hp3_173 hp4_179 hp1_lt hp2_lt
        hp12 hp23 hp34 hn_def hn_lt hDelta_big hDelta_ratio
    exact not_weird_of_excess_subset hn_pos hWeird T hT_sub hT_sum
  · have hDelta_small : Delta = 6 ∨ Delta = 18 := by omega
    rcases hDelta_small with hD6 | hD18
    · exact delta6_elim he3_lo he19_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp4_p hp1_odd hp2_odd hp3_odd hp4_odd
        hp1_163 hp2_167 hp3_173 hp4_179 hp1_lt hp2_lt hp12 hp23 hp34
        hn_def hn_lt hDef (by dsimp only [Delta] at hD6; omega) hsig_n
    · -- Delta = 18 = 7 + 11
      have hn_ge : 100 < n := by
        have h3_ge : 81 ≤ 3 ^ e3 := by
          calc 81 = 3 ^ 4 := by decide
            _ ≤ 3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_lo
        have hrest : 0 < 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
          have : 0 < 19 ^ e19 := by positivity
          have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
          have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
          have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
          have : 0 < p4 ^ a4 := Nat.pow_pos (by omega)
          positivity
        rw [hn_def]
        have hre : 3 ^ e3 * 77 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 =
            (3 ^ e3 * 77) * (19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
        rw [hre]
        calc 100 < 81 * 77 := by decide
          _ ≤ 3 ^ e3 * 77 := Nat.mul_le_mul_right 77 h3_ge
          _ ≤ (3 ^ e3 * 77) * (19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
              Nat.le_mul_of_pos_right _ hrest
      have h7_mem : 7 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨by
        rw [hn_def]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 7 ∣ 77) _) _) _) _) _) _, by omega⟩
      have h11_mem : 11 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨by
        rw [hn_def]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 11 ∣ 77) _) _) _) _) _) _, by omega⟩
      have hT_sub : ({7, 11} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h7_mem
        · exact h11_mem
      exact not_weird_of_excess_subset hn_pos hWeird {7, 11} hT_sub (by
        change ∑ d ∈ ({7, 11} : Finset ℕ), d = Delta
        rw [hD18]; decide)

end Erdos470Cutoff159P3P7P11P19H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  Erdos470Cutoff159P3P7P11P19H2.main_proof
