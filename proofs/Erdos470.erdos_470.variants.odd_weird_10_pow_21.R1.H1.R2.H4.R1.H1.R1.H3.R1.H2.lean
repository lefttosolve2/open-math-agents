import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R1.H3.R1.H2

For any odd primitive abundant integer `n < 10^21` with `10` distinct prime factors,
`4 ≤ n.factorization 3`, `5 ∣ n`, and excess `E = sigma 1 n - 2 * n ∈ [2, 22, 26, 34, 38]`:
1. Since `3 ∤ E` and `5 ∤ E`, neither `3` nor `5` divides `sigma 1 n`, forcing `v_5(n) ≥ 2` even.
2. Excesses `26, 34, 38` are immediately realized as sums of proper divisors `{1, 25}`, `{9, 25}`,
   `{1, 3, 9, 25}`, yielding `n.Pseudoperfect`.
3. For `E ∈ {2, 22}`, primitive abundancy rules out `7 ∣ n`, `11 ∣ n`, and `13 ∣ n`.
4. An elementary product inequality `(∏ (1 + x_i)) ≥ (1 + g)^k` forces
   `(v_3(n), v_5(n)) ∈ {(4, 2), (5, 2), (6, 2)}` and all eight remaining prime factors to have
   exponent `1` and satisfy `37 ≤ p`, `p % 3 = 1`, `p % 5 ≠ 4`.
5. A kernel-checked pruned search eliminates every remaining 8-tuple of primes.
-/

namespace OMA.OddWeirdTenExcessFive

open Finset ArithmeticFunction

private def LIMIT : ℕ := 10 ^ 21
private def TAIL : ℕ := 1100

private def validPrimes : List ℕ :=
  [37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241,
   271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487,
   523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733,
   751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033,
   1051, 1063, 1087, 1093]

/- ### Section 1: Basic divisor-sum and prime-power lemmas -/

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private lemma abundant_sigma {n : ℕ} (h : n.Abundant) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h

private lemma pseudoperfect_of_excess {n : ℕ} (ha : n.Abundant) {T : Finset ℕ}
    (hT : T ⊆ n.properDivisors) (hsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨ha.pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h1 := Finset.sum_sdiff (f := id) hT
  have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← sigma_one_apply] at h2
  have h3 := abundant_sigma ha
  simp only [id_eq] at h1 hsum
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_pow_mono {p : ℕ} (hp : p.Prime) {e1 e2 : ℕ} (hle : e1 ≤ e2) :
    sigma 1 (p ^ e1) * p ^ e2 ≤ sigma 1 (p ^ e2) * p ^ e1 := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [sigma_prime_pow_succ hp m, pow_succ]
    calc
      sigma 1 (p ^ e1) * (p ^ m * p) = (sigma 1 (p ^ e1) * p ^ m) * p := by ring
      _ ≤ (sigma 1 (p ^ m) * p ^ e1) * p := Nat.mul_le_mul_right p ih
      _ ≤ (sigma 1 (p ^ m) * p + 1) * p ^ e1 := by
        have : (sigma 1 (p ^ m) * p + 1) * p ^ e1 = (sigma 1 (p ^ m) * p ^ e1) * p + p ^ e1 := by ring
        omega

private lemma sigma_one_apply_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [← pow_one p, sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

private lemma list_map_prod_toFinset {α : Type*} [DecidableEq α] (L : List α) (f : α → ℕ)
    (hnd : L.Nodup) : (L.map f).prod = ∏ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using ha), ih ht]

private lemma primeFactors_card_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : a ≠ 0) (hb : b ≠ 0) : (p ^ a * q ^ b).primeFactors.card = 2 := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_pow p ha, Nat.primeFactors_pow q hb, hp.primeFactors, hq.primeFactors,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hpq)]
  simp

private lemma primeFactors_three {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (p ^ a * (q ^ b * r ^ c)).primeFactors = {p, q, r} := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero)
        (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hr.ne_zero)),
    Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hr.ne_zero),
    Nat.primeFactors_pow p ha, Nat.primeFactors_pow q hb, Nat.primeFactors_pow r hc,
    hp.primeFactors, hq.primeFactors, hr.primeFactors]
  ext x; simp; tauto

private lemma sigma_pow_ge_one {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * sigma 1 (p ^ e) := by
  have h := sigma_pow_mono hp he
  rw [pow_one, sigma_one_apply_prime hp] at h
  linarith

private lemma sigma_pow_ge_two {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 2 ≤ e) :
    (p ^ 2 + p + 1) * p ^ e ≤ p ^ 2 * sigma 1 (p ^ e) := by
  have h := sigma_pow_mono hp he
  have h2 : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
    ring
  rw [h2] at h
  linarith

private lemma sigma_prime_pow_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn).pow_left _
  have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  refine ⟨sigma 1 (n / p ^ n.factorization p), ?_⟩
  rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hmul]

private lemma sigma_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [isMultiplicative_sigma.map_prod]
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

private lemma sigma_five_pow_mod_three_of_odd {e : ℕ} (he : Odd e) :
    3 ∣ sigma 1 (5 ^ e) := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    have h : sigma 1 (5 ^ 1) = 6 := by
      rw [pow_one, sigma_one_apply_prime (by decide : Nat.Prime 5)]
    rw [show 2 * 0 + 1 = 1 from rfl, h]
    decide
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, sigma_prime_pow_succ (by decide : Nat.Prime 5),
      sigma_prime_pow_succ (by decide : Nat.Prime 5)]
    obtain ⟨m, hm⟩ := ih
    refine ⟨m * 25 + 2, ?_⟩
    omega

private lemma proper_divisor_of_card_lt {d n : ℕ} (_hd0 : 0 < d) (hdn : d ∣ n)
    (hcard : d.primeFactors.card < n.primeFactors.card) :
    d ∈ n.properDivisors := by
  apply Nat.mem_properDivisors.mpr
  refine ⟨hdn, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
    intro hn0; subst hn0; simp at hcard)) hdn) ?_⟩
  rintro rfl
  exact lt_irrefl _ hcard

private lemma coprime_finset_prod_pow {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ n.primeFactors) (hB : B ⊆ n.primeFactors) (hdisj : Disjoint A B) :
    Nat.Coprime (∏ p ∈ A, p ^ n.factorization p) (∏ q ∈ B, q ^ n.factorization q) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hp =>
    Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq)
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hA hp))
    (Nat.prime_of_mem_primeFactors (hB hq))).mpr hpq).pow _ _

private lemma prod_sigma_ge_ratio {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, (p + 1)) * (∏ p ∈ S, p ^ n.factorization p) ≤
      (∏ p ∈ S, p) * (∏ p ∈ S, sigma 1 (p ^ n.factorization p)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hmem := hS hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have he : 1 ≤ n.factorization p := by
    have hpos : n.factorization p ≠ 0 :=
      (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hmem))
    omega
  exact sigma_pow_ge_one hprime he

private lemma prod_le_prod_pow {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ≤ ∏ p ∈ S, p ^ n.factorization p := by
  refine Finset.prod_le_prod' fun p hp => ?_
  have hmem := hS hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have he : 1 ≤ n.factorization p := by
    have hpos : n.factorization p ≠ 0 :=
      (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hmem))
    omega
  calc
    p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hprime.pos he

/- ### Section 2: Elementary AM-GM product inequality (pure `Real.sqrt`) -/

private lemma one_add_mul_one_add_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + Real.sqrt (a * b)) ^ 2 ≤ (1 + a) * (1 + b) := by
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  have h2 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
  have h3 : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  have h4 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  nlinarith

private lemma prod_one_add_ge_eight {x : Fin 8 → ℝ} {g : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hg : 0 ≤ g) (hprod : g ^ 8 ≤ ∏ i, x i) :
    (1 + g) ^ 8 ≤ ∏ i, (1 + x i) := by
  let a0 := Real.sqrt (x 0 * x 1)
  let a1 := Real.sqrt (x 2 * x 3)
  let a2 := Real.sqrt (x 4 * x 5)
  let a3 := Real.sqrt (x 6 * x 7)
  let b0 := Real.sqrt (a0 * a1)
  let b1 := Real.sqrt (a2 * a3)
  let c := Real.sqrt (b0 * b1)
  have ha0 : 0 ≤ a0 := Real.sqrt_nonneg _
  have ha1 : 0 ≤ a1 := Real.sqrt_nonneg _
  have ha2 : 0 ≤ a2 := Real.sqrt_nonneg _
  have ha3 : 0 ≤ a3 := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b0 := Real.sqrt_nonneg _
  have hb1 : 0 ≤ b1 := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc8 : c ^ 8 = ∏ i, x i := by
    have h1 : c ^ 2 = b0 * b1 := Real.sq_sqrt (mul_nonneg hb0 hb1)
    have h2 : b0 ^ 2 = a0 * a1 := Real.sq_sqrt (mul_nonneg ha0 ha1)
    have h3 : b1 ^ 2 = a2 * a3 := Real.sq_sqrt (mul_nonneg ha2 ha3)
    have h4 : a0 ^ 2 = x 0 * x 1 := Real.sq_sqrt (mul_nonneg (hx 0) (hx 1))
    have h5 : a1 ^ 2 = x 2 * x 3 := Real.sq_sqrt (mul_nonneg (hx 2) (hx 3))
    have h6 : a2 ^ 2 = x 4 * x 5 := Real.sq_sqrt (mul_nonneg (hx 4) (hx 5))
    have h7 : a3 ^ 2 = x 6 * x 7 := Real.sq_sqrt (mul_nonneg (hx 6) (hx 7))
    have h8 : c ^ 8 = ((c ^ 2) ^ 2) ^ 2 := by ring
    rw [h8, h1, mul_pow, h2, h3, mul_pow, mul_pow, mul_pow, h4, h5, h6, h7]
    simp only [Fin.prod_univ_eight]
    ring
  have hgc : g ≤ c := by
    have hpow : g ^ 8 ≤ c ^ 8 := hc8 ▸ hprod
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hc hpow
  have hs1 : (1 + g) ^ 8 ≤ (1 + c) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
  have hs2 : (1 + c) ^ 2 ≤ (1 + b0) * (1 + b1) := one_add_mul_one_add_ge hb0 hb1
  have hs3 : (1 + b0) ^ 2 ≤ (1 + a0) * (1 + a1) := one_add_mul_one_add_ge ha0 ha1
  have hs4 : (1 + b1) ^ 2 ≤ (1 + a2) * (1 + a3) := one_add_mul_one_add_ge ha2 ha3
  have hs5 : (1 + a0) ^ 2 ≤ (1 + x 0) * (1 + x 1) := one_add_mul_one_add_ge (hx 0) (hx 1)
  have hs6 : (1 + a1) ^ 2 ≤ (1 + x 2) * (1 + x 3) := one_add_mul_one_add_ge (hx 2) (hx 3)
  have hs7 : (1 + a2) ^ 2 ≤ (1 + x 4) * (1 + x 5) := one_add_mul_one_add_ge (hx 4) (hx 5)
  have hs8 : (1 + a3) ^ 2 ≤ (1 + x 6) * (1 + x 7) := one_add_mul_one_add_ge (hx 6) (hx 7)
  have hstep1 : (1 + c) ^ 8 ≤ ((1 + b0) * (1 + b1)) ^ 4 := by
    have : (1 + c) ^ 8 = ((1 + c) ^ 2) ^ 4 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) hs2 4
  have hstep2 : ((1 + b0) * (1 + b1)) ^ 4 ≤ ((1 + a0) * (1 + a1) * ((1 + a2) * (1 + a3))) ^ 2 := by
    have : ((1 + b0) * (1 + b1)) ^ 4 = ((1 + b0) ^ 2 * (1 + b1) ^ 2) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hs3 hs4 (by positivity) (by positivity)) 2
  have hstep3 : ((1 + a0) * (1 + a1) * ((1 + a2) * (1 + a3))) ^ 2 ≤ ∏ i, (1 + x i) := by
    have : ((1 + a0) * (1 + a1) * ((1 + a2) * (1 + a3))) ^ 2 =
        ((1 + a0) ^ 2 * (1 + a1) ^ 2) * ((1 + a2) ^ 2 * (1 + a3) ^ 2) := by ring
    rw [this, Fin.prod_univ_eight]
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
    have hx4 := hx 4; have hx5 := hx 5; have hx6 := hx 6; have hx7 := hx 7
    have hm1 := mul_le_mul hs5 hs6 (by positivity) (by positivity)
    have hm2 := mul_le_mul hs7 hs8 (by positivity) (by positivity)
    have hm3 := mul_le_mul hm1 hm2 (by positivity) (by positivity)
    linarith
  exact hs1.trans (hstep1.trans (hstep2.trans hstep3))

private lemma prod_one_add_ge_list (L : List ℕ) (hlen : L.length ≤ 8)
    (hpos : ∀ p ∈ L, 0 < p) {a b : ℕ} (hb : 0 < b)
    (hprod : L.prod * a ^ L.length ≤ b ^ L.length) :
    L.prod * (b + a) ^ L.length ≤ b ^ L.length * (L.map (· + 1)).prod := by
  let P1 : ℕ := (L.map (· + 1)).prod
  let g : ℝ := (a : ℝ) / (b : ℝ)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hg : 0 ≤ g := by positivity
  let x : Fin 8 → ℝ := fun i =>
    if h : i.val < L.length then (1 : ℝ) / (L[i.val] : ℝ) else g
  have hx : ∀ i : Fin 8, 0 ≤ x i := by
    intro i
    dsimp only [x]
    split_ifs with h
    · positivity
    · exact hg
  have hLpos : (0 : ℝ) < (L.prod : ℝ) := by
    have : 0 < L.prod := List.prod_pos hpos
    exact_mod_cast this
  have hcard1 : (Finset.univ.filter (fun i : Fin 8 => i.val < L.length)).card = L.length := by
    have hbij : (Finset.univ.filter (fun i : Fin 8 => i.val < L.length)).card =
        (Finset.univ : Finset (Fin L.length)).card :=
      Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa using hbij
  have hcard2 : (Finset.univ.filter (fun i : Fin 8 => ¬ i.val < L.length)).card = 8 - L.length := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 8)))
      (p := fun i : Fin 8 => i.val < L.length)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    omega
  have hfin_prod_L : ∏ i : Fin L.length, (L[i.val] : ℝ) = (L.prod : ℝ) := by
    have hlp : (L.prod : ℝ) = (L.map (fun p : ℕ => (p : ℝ))).prod := by simp
    rw [hlp]
    have hof : List.ofFn (fun i : Fin L.length => (L[i.val] : ℝ)) =
        L.map (fun p : ℕ => (p : ℝ)) := by
      apply List.ext_getElem <;> simp
    rw [← hof, List.prod_ofFn]
  have hfin_prod_L1 : ∏ i : Fin L.length, ((L[i.val] + 1 : ℕ) : ℝ) = (P1 : ℝ) := by
    have hlp : (P1 : ℝ) = (L.map (fun p : ℕ => ((p + 1 : ℕ) : ℝ))).prod := by
      dsimp only [P1]
      rw [Nat.cast_list_prod, List.map_map]
      rfl
    rw [hlp]
    have hof : List.ofFn (fun i : Fin L.length => ((L[i.val] + 1 : ℕ) : ℝ)) =
        L.map (fun p : ℕ => ((p + 1 : ℕ) : ℝ)) := by
      apply List.ext_getElem <;> simp
    rw [← hof, List.prod_ofFn]
  have hsplit : (Finset.univ : Finset (Fin 8)) =
      (Finset.univ.filter fun i : Fin 8 => i.val < L.length) ∪
      (Finset.univ.filter fun i : Fin 8 => ¬ i.val < L.length) := by
    ext i; simp; exact lt_or_ge _ _
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin 8 => i.val < L.length)
      (Finset.univ.filter fun i : Fin 8 => ¬ i.val < L.length) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hprod_x : ∏ i : Fin 8, x i = (1 / (L.prod : ℝ)) * g ^ (8 - L.length) := by
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < L.length), x i =
          ∏ i : Fin L.length, (1 : ℝ) / (L[i.val] : ℝ) :=
        Finset.prod_bij (fun (i : Fin 8) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by
            have hlt := (Finset.mem_filter.mp hi).2
            simp [x, hlt])
      rw [h1, Finset.prod_div_distrib, Finset.prod_const_one, hfin_prod_L]
    · have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ i.val < L.length), x i =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ i.val < L.length), g :=
        Finset.prod_congr rfl fun i hi => by
          have hnlt := (Finset.mem_filter.mp hi).2
          simp [x, hnlt]
      rw [h2, Finset.prod_const, hcard2]
  have hprod_1x : ∏ i : Fin 8, (1 + x i) =
      ((P1 : ℝ) / (L.prod : ℝ)) * (1 + g) ^ (8 - L.length) := by
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < L.length), (1 + x i) =
          ∏ i : Fin L.length, ((L[i.val] + 1 : ℕ) : ℝ) / (L[i.val] : ℝ) :=
        Finset.prod_bij (fun (i : Fin 8) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by
            have hlt := (Finset.mem_filter.mp hi).2
            have hpi : (0 : ℝ) < (L[i.val] : ℝ) := by
              exact_mod_cast hpos L[i.val] (List.getElem_mem hlt)
            simp only [x, hlt, dite_true, Nat.cast_add, Nat.cast_one]
            field_simp [hpi.ne'])
      rw [h1, Finset.prod_div_distrib, hfin_prod_L1, hfin_prod_L]
    · have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ i.val < L.length), (1 + x i) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ i.val < L.length), (1 + g) :=
        Finset.prod_congr rfl fun i hi => by
          have hnlt := (Finset.mem_filter.mp hi).2
          simp [x, hnlt]
      rw [h2, Finset.prod_const, hcard2]
  have hg_pow : g ^ L.length ≤ 1 / (L.prod : ℝ) := by
    rw [le_div_iff₀ hLpos]
    dsimp only [g]
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hbR _), one_mul]
    exact_mod_cast (by simpa [mul_comm] using hprod : a ^ L.length * L.prod ≤ b ^ L.length)
  have hg8 : g ^ 8 ≤ ∏ i : Fin 8, x i := by
    rw [hprod_x]
    conv_lhs => rw [show (8 : ℕ) = L.length + (8 - L.length) by omega]
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hg_pow (pow_nonneg hg _)
  have hmain := prod_one_add_ge_eight hx hg hg8
  rw [hprod_1x] at hmain
  have hpow8 : (1 + g) ^ 8 = (1 + g) ^ L.length * (1 + g) ^ (8 - L.length) := by
    conv_lhs => rw [show (8 : ℕ) = L.length + (8 - L.length) by omega]
    rw [pow_add]
  rw [hpow8] at hmain
  have h1g : (1 + g) ^ L.length ≤ (P1 : ℝ) / (L.prod : ℝ) :=
    le_of_mul_le_mul_right hmain (pow_pos (by linarith) _)
  rw [le_div_iff₀ hLpos] at h1g
  have h1g' : 1 + g = ((b + a : ℕ) : ℝ) / (b : ℝ) := by
    dsimp only [g]
    rw [Nat.cast_add]
    field_simp [hbR.ne']
  rw [h1g', div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hbR _)] at h1g
  have hcast : ((L.prod * (b + a) ^ L.length : ℕ) : ℝ) ≤
      ((b ^ L.length * P1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
    linarith
  exact_mod_cast hcast

/- ### Section 3: Universal AM-GM elimination lemma for exponents -/

private lemma amgm_elim {n E : ℕ} (hn : n < LIMIT) (hE : sigma 1 n = 2 * n + E) (hEle : E ≤ 22)
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (hScard : S.card ≤ 8)
    {m : ℕ} (_hm_pos : 0 < m)
    (hm_mul : m * (∏ p ∈ S, p ^ n.factorization p) = n)
    (hm_cop : Nat.Coprime m (∏ p ∈ S, p ^ n.factorization p))
    {num den mult a b nlo : ℕ} (hb : 0 < b) (hnlo : nlo ≤ n)
    (hrat : num * m ≤ den * sigma 1 m)
    (hmult : mult * (m * ∏ p ∈ S, p) ≤ n)
    (hsize : LIMIT * a ^ S.card ≤ mult * m * b ^ S.card)
    (hgap : den * b ^ S.card * (2 * nlo + 22) < num * nlo * (b + a) ^ S.card) : False := by
  let L := S.sort (· ≤ ·)
  have hLlen : L.length = S.card := Finset.length_sort _
  have hLnd : L.Nodup := Finset.sort_nodup _ _
  have hLmem : ∀ p, p ∈ L ↔ p ∈ S := fun p => Finset.mem_sort _
  have hLpos : ∀ p ∈ L, 0 < p := fun p hp =>
    (Nat.prime_of_mem_primeFactors (hS ((hLmem p).mp hp))).pos
  have hLprod : L.prod = ∏ p ∈ S, p := by
    rw [← List.map_id L, list_map_prod_toFinset L id hLnd]
    congr 1; ext p; simp [hLmem]
  have hLprod1 : (L.map (· + 1)).prod = ∏ p ∈ S, (p + 1) := by
    rw [list_map_prod_toFinset L (· + 1) hLnd]
    congr 1; ext p; simp [hLmem]
  by_cases hbig : b ^ S.card < L.prod * a ^ S.card
  · have h1 : LIMIT * a ^ S.card < mult * m * (L.prod * a ^ S.card) := calc
      LIMIT * a ^ S.card ≤ mult * m * b ^ S.card := hsize
      _ < mult * m * (L.prod * a ^ S.card) := by
        have hm0 : 0 < mult * m := by
          by_contra! h0
          have hzero : mult * m = 0 := by omega
          rw [hzero, zero_mul] at hsize
          have ha0 : a ^ S.card = 0 :=
            (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hsize)).resolve_left (by decide)
          rw [ha0, mul_zero] at hbig
          omega
        exact Nat.mul_lt_mul_of_pos_left hbig hm0
    have h2 : mult * m * (L.prod * a ^ S.card) ≤ n * a ^ S.card := by
      rw [← mul_assoc, hLprod]
      have : mult * m * (∏ p ∈ S, p) = mult * (m * ∏ p ∈ S, p) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hmult
    have h3 : LIMIT * a ^ S.card < n * a ^ S.card := lt_of_lt_of_le h1 h2
    have h4 : LIMIT < n := Nat.lt_of_mul_lt_mul_right h3
    omega
  · have hbig' : L.prod * a ^ L.length ≤ b ^ L.length := by rw [hLlen]; omega
    have hamgm := prod_one_add_ge_list L (by omega) hLpos hb hbig'
    rw [hLlen, hLprod, hLprod1] at hamgm
    have hsig_n : sigma 1 n = sigma 1 m * ∏ p ∈ S, sigma 1 (p ^ n.factorization p) := by
      conv_lhs => rw [← hm_mul]
      rw [isMultiplicative_sigma.map_mul_of_coprime hm_cop]
      congr 1
      rw [isMultiplicative_sigma.map_prod]
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS hp))
        (Nat.prime_of_mem_primeFactors (hS hq))).mpr hpq).pow _ _
    have hprod_sig := prod_sigma_ge_ratio hS
    have hcore : num * n * (∏ p ∈ S, (p + 1)) ≤ den * (∏ p ∈ S, p) * sigma 1 n := by
      calc
        num * n * (∏ p ∈ S, (p + 1))
            = (num * m) * ((∏ p ∈ S, (p + 1)) * (∏ p ∈ S, p ^ n.factorization p)) := by
              conv_lhs => rw [← hm_mul]
              ring
        _ ≤ (den * sigma 1 m) * ((∏ p ∈ S, p) * (∏ p ∈ S, sigma 1 (p ^ n.factorization p))) :=
              Nat.mul_le_mul hrat hprod_sig
        _ = den * (∏ p ∈ S, p) * sigma 1 n := by rw [hsig_n]; ring
    have hPpos : 0 < ∏ p ∈ S, p := by rw [← hLprod]; exact List.prod_pos hLpos
    have hcomb : num * n * (b + a) ^ S.card * (∏ p ∈ S, p) ≤
        den * b ^ S.card * (2 * n + 22) * (∏ p ∈ S, p) := by
      calc
        num * n * (b + a) ^ S.card * (∏ p ∈ S, p)
            = num * n * ((∏ p ∈ S, p) * (b + a) ^ S.card) := by ring
        _ ≤ num * n * (b ^ S.card * ∏ p ∈ S, (p + 1)) := Nat.mul_le_mul_left _ hamgm
        _ = b ^ S.card * (num * n * ∏ p ∈ S, (p + 1)) := by ring
        _ ≤ b ^ S.card * (den * (∏ p ∈ S, p) * sigma 1 n) := Nat.mul_le_mul_left _ hcore
        _ ≤ b ^ S.card * (den * (∏ p ∈ S, p) * (2 * n + 22)) := by
              have : sigma 1 n ≤ 2 * n + 22 := by omega
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
        _ = den * b ^ S.card * (2 * n + 22) * (∏ p ∈ S, p) := by ring
    have hcancel : num * n * (b + a) ^ S.card ≤ den * b ^ S.card * (2 * n + 22) :=
      Nat.le_of_mul_le_mul_right hcomb hPpos
    have hslope : 2 * den * b ^ S.card ≤ num * (b + a) ^ S.card := by
      by_contra! hlt
      have hnlo_pos : 0 < nlo := by
        by_contra! h0
        have : nlo = 0 := by omega
        rw [this] at hgap; simp at hgap
      have h1 : num * nlo * (b + a) ^ S.card < 2 * den * b ^ S.card * nlo := by
        calc num * nlo * (b + a) ^ S.card = num * (b + a) ^ S.card * nlo := by ring
          _ < (2 * den * b ^ S.card) * nlo := Nat.mul_lt_mul_of_pos_right hlt hnlo_pos
      have h2 : 2 * den * b ^ S.card * nlo ≤ den * b ^ S.card * (2 * nlo + 22) := by
        have : den * b ^ S.card * (2 * nlo + 22) =
            2 * den * b ^ S.card * nlo + 22 * den * b ^ S.card := by ring
        omega
      omega
    have hfinal : (num * (b + a) ^ S.card - 2 * den * b ^ S.card) * nlo ≤
        (num * (b + a) ^ S.card - 2 * den * b ^ S.card) * n :=
      Nat.mul_le_mul_left _ hnlo
    zify [hslope] at hfinal
    have hgapZ : (den * b ^ S.card * (2 * nlo + 22) : ℤ) < (num * nlo * (b + a) ^ S.card : ℤ) := by
      exact_mod_cast hgap
    have hcancelZ : (num * n * (b + a) ^ S.card : ℤ) ≤ (den * b ^ S.card * (2 * n + 22) : ℤ) := by
      exact_mod_cast hcancel
    linarith

/- ### Section 4: Kernel-verified pruned search for e3 ∈ {4, 5, 6}, e5 = 2 -/

private def ceilRootSearch (M r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo then hi
    else
      let mid := (lo + hi) / 2
      if M ≤ mid ^ r then ceilRootSearch M r fuel lo mid
      else ceilRootSearch M r fuel (mid + 1) hi

private def findHi (M r : ℕ) : ℕ → ℕ → ℕ
  | 0, hi => hi
  | fuel + 1, hi => if M ≤ hi ^ r then hi else findHi M r fuel (hi * 2)

private def ceilRoot (M r : ℕ) : ℕ :=
  if M ≤ 1 then 1
  else
    let hi := findHi M r 40 2
    ceilRootSearch M r 40 (hi / 2) hi

private def searchLoop (allowedE : List ℕ) (r : ℕ) (cur_n cur_s prev : ℕ)
    (sub : List ℕ → ℕ → ℕ → ℕ → Bool) : List ℕ → Bool
  | [] =>
    let mp := TAIL ^ (r + 2)
    decide (LIMIT ≤ cur_n * mp) || decide (cur_s * (TAIL + 1) ^ (r + 2) ≤ 2 * cur_n * mp)
  | p :: rest =>
    let mp := p ^ (r + 2)
    if LIMIT ≤ cur_n * mp then true
    else if cur_s * (p + 1) ^ (r + 2) ≤ 2 * cur_n * mp then true
    else
      let nxt_n := cur_n * p
      let nxt_s := cur_s * (p + 1)
      (if 2 * nxt_n ≤ nxt_s then true else sub rest nxt_n nxt_s p) &&
      searchLoop allowedE r cur_n cur_s prev sub rest

private def search (allowedE : List ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, _, cur_n, cur_s, prev =>
    let D := 2 * cur_n - cur_s
    allowedE.all fun E =>
      if cur_s ≤ E then true
      else
        let q := (cur_s - E) / D
        decide ((cur_s - E) % D ≠ 0) || decide (LIMIT ≤ cur_n * q) || decide (q ≤ prev)
  | r + 2, ps, cur_n, cur_s, prev =>
    let k := r + 2
    let min_lo := ps.headD TAIL
    let min_p := min_lo ^ k
    if LIMIT ≤ cur_n * min_p then true
    else if cur_s * (min_lo + 1) ^ k ≤ 2 * cur_n * min_p then true
    else
      let T := ceilRoot ((LIMIT - 1) / cur_n) k
      if decide (0 < T) && decide (LIMIT ≤ cur_n * T ^ k) &&
          decide ((2 * cur_n * min_p + 22) * T ^ k < cur_s * (T + 1) ^ k * min_p) then true
      else searchLoop allowedE r cur_n cur_s prev (search allowedE (r + 1)) ps

private lemma list_prod_ge_pow {L : List ℕ} {m : ℕ} (hm : ∀ q ∈ L, m ≤ q) :
    m ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hm q (by simp)) (ih fun x hx => hm x (List.mem_cons_of_mem _ hx))

private lemma list_ratio_le_pow {L : List ℕ} {m : ℕ} (hge : ∀ q ∈ L, m ≤ q) :
    (L.map (· + 1)).prod * m ^ L.length ≤ (m + 1) ^ L.length * L.prod := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have hq : m ≤ q := hge q (by simp)
    have h1 : (q + 1) * m ≤ (m + 1) * q := by nlinarith
    have h2 := ih fun x hx => hge x (List.mem_cons_of_mem _ hx)
    calc
      (q + 1) * (qs.map (· + 1)).prod * (m * m ^ qs.length)
          = ((q + 1) * m) * ((qs.map (· + 1)).prod * m ^ qs.length) := by ring
      _ ≤ ((m + 1) * q) * ((m + 1) ^ qs.length * qs.prod) := Nat.mul_le_mul h1 h2
      _ = (m + 1) * (m + 1) ^ qs.length * (q * qs.prod) := by ring

set_option maxHeartbeats 1000000 in
private lemma valid_prime_mem_or_ge {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p)
    (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) : p ∈ validPrimes ∨ TAIL ≤ p := by
  by_cases hlt : p < TAIL
  · left
    have hdec : (List.range TAIL).all (fun i =>
        decide (i < 37) || decide (i % 3 ≠ 1) || decide (i % 5 = 4) ||
        decide (i ∈ validPrimes) || !decide (Nat.Prime i)) = true := by decide +kernel
    have hm := List.all_eq_true.mp hdec p (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hm
    rcases hm with (((h1 | h2) | h3') | h4) | h5'
    · omega
    · exact (h2 h3).elim
    · exact (h5 h3').elim
    · exact h4
    · exact (h5' hp).elim
  · exact Or.inr (by omega)

private lemma validPrimes_sorted : validPrimes.Pairwise (· < ·) := by decide

private lemma validPrimes_bounds : ∀ x ∈ validPrimes, 0 < x ∧ x < TAIL := by decide

private lemma headD_le_of_mem_or_ge {ps : List ℕ} {q : ℕ}
    (hsort : ps.Pairwise (· < ·)) (hlt : ∀ x ∈ ps, 0 < x ∧ x < TAIL)
    (hq : q ∈ ps ∨ TAIL ≤ q) : ps.headD TAIL ≤ q := by
  cases ps with
  | nil =>
    simp only [List.headD_nil]
    rcases hq with hm | hge
    · simp at hm
    · exact hge
  | cons p rest =>
    simp only [List.headD_cons]
    rcases hq with hm | hge
    · rcases List.mem_cons.mp hm with rfl | hr
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hsort).1 q hr).le
    · exact le_trans (hlt p (by simp)).2.le hge

private lemma headD_pos {ps : List ℕ} (hpos : ∀ x ∈ ps, 0 < x ∧ x < TAIL) :
    0 < ps.headD TAIL := by
  cases ps with
  | nil => decide
  | cons p rest => exact (hpos p (by simp)).1

private lemma prune_by_bound {n cur_n cur_s m : ℕ} {qs : List ℕ}
    (hn : n < LIMIT) (hab : 2 * n < sigma 1 n)
    (hm_pos : 0 < m) (hge : ∀ q ∈ qs, m ≤ q)
    (hmul : cur_n * qs.prod = n)
    (hsig : cur_s * (qs.map (· + 1)).prod = sigma 1 n) :
    ¬ (LIMIT ≤ cur_n * m ^ qs.length) ∧
      ¬ (cur_s * (m + 1) ^ qs.length ≤ 2 * cur_n * m ^ qs.length) := by
  have hmp : m ^ qs.length ≤ qs.prod := list_prod_ge_pow hge
  constructor
  · intro hle
    have : LIMIT ≤ n := by
      calc LIMIT ≤ cur_n * m ^ qs.length := hle
        _ ≤ cur_n * qs.prod := Nat.mul_le_mul_left _ hmp
        _ = n := hmul
    omega
  · intro hle
    have hrat := list_ratio_le_pow hge
    have h1 : sigma 1 n * m ^ qs.length ≤ 2 * n * m ^ qs.length := calc
      sigma 1 n * m ^ qs.length
          = cur_s * ((qs.map (· + 1)).prod * m ^ qs.length) := by rw [← hsig]; ring
      _ ≤ cur_s * ((m + 1) ^ qs.length * qs.prod) := Nat.mul_le_mul_left _ hrat
      _ = (cur_s * (m + 1) ^ qs.length) * qs.prod := by ring
      _ ≤ (2 * cur_n * m ^ qs.length) * qs.prod := Nat.mul_le_mul_right _ hle
      _ = 2 * n * m ^ qs.length := by rw [← hmul]; ring
    have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos hm_pos _)
    omega

private lemma searchLoop_sound {allowedE : List ℕ} {n : ℕ}
    (hn : n < LIMIT) (hab : 2 * n < sigma 1 n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    {r : ℕ} {sub : List ℕ → ℕ → ℕ → ℕ → Bool}
    (hsub : ∀ (rest qrest : List ℕ) (nxt_n nxt_s p : ℕ),
      qrest.length = r + 1 →
      qrest.Pairwise (· < ·) →
      (∀ q ∈ qrest, p < q) →
      (∀ q ∈ qrest, q.Prime ∧ (q ∈ rest ∨ TAIL ≤ q)) →
      rest.Pairwise (· < ·) →
      (∀ x ∈ rest, 0 < x ∧ x < TAIL) →
      0 < nxt_n →
      nxt_n * qrest.prod = n →
      nxt_s * (qrest.map (· + 1)).prod = sigma 1 n →
      sigma 1 nxt_n = nxt_s →
      (∀ q ∈ qrest, nxt_n.Coprime q) →
      nxt_s < 2 * nxt_n →
      sub rest nxt_n nxt_s p = true → False) :
    ∀ (ps qs : List ℕ) (cur_n cur_s prev : ℕ),
      qs.length = r + 2 →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, prev < q) →
      (∀ q ∈ qs, q.Prime ∧ (q ∈ ps ∨ TAIL ≤ q)) →
      ps.Pairwise (· < ·) →
      (∀ x ∈ ps, 0 < x ∧ x < TAIL) →
      0 < cur_n →
      cur_n * qs.prod = n →
      cur_s * (qs.map (· + 1)).prod = sigma 1 n →
      sigma 1 cur_n = cur_s →
      (∀ q ∈ qs, cur_n.Coprime q) →
      cur_s < 2 * cur_n →
      searchLoop allowedE r cur_n cur_s prev sub ps = true → False := by
  intro ps
  induction ps with
  | nil =>
    intro qs cur_n cur_s prev hlen _ _ hqs _ _ _ hmul hsig _ _ _ hok
    have hge : ∀ q ∈ qs, TAIL ≤ q := fun q hq => by
      rcases (hqs q hq).2 with hm | hg
      · simp at hm
      · exact hg
    have ⟨h1, h2⟩ := prune_by_bound hn hab (by decide : 0 < TAIL) hge hmul hsig
    rw [hlen] at h1 h2
    simp only [searchLoop, Bool.or_eq_true, decide_eq_true_eq] at hok
    exact hok.elim h1 h2
  | cons p rest ih =>
    intro qs cur_n cur_s prev hlen hqsort hprev hqs hpsort hplt hcnpos hmul hsig hcs hcop hlt hok
    have hp_bounds := hplt p (by simp)
    have hrest_bounds : ∀ x ∈ rest, 0 < x ∧ x < TAIL := fun x hx =>
      hplt x (List.mem_cons_of_mem _ hx)
    have hrest_sort : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpsort).2
    have hge : ∀ q ∈ qs, p ≤ q := fun q hq =>
      headD_le_of_mem_or_ge hpsort hplt (hqs q hq).2
    have ⟨h1, h2⟩ := prune_by_bound hn hab hp_bounds.1 hge hmul hsig
    rw [hlen] at h1 h2
    simp only [searchLoop, if_neg h1, if_neg h2, Bool.and_eq_true] at hok
    obtain ⟨hbranch, hnext⟩ := hok
    cases qs with
    | nil => simp at hlen
    | cons q0 qrest =>
      have hq0_ge : p ≤ q0 := hge q0 (by simp)
      by_cases heq : q0 = p
      · subst heq
        have hqrest_len : qrest.length = r + 1 := by simp only [List.length_cons] at hlen; omega
        obtain ⟨hq0_lt, hqrest_sort⟩ := List.pairwise_cons.mp hqsort
        have hqrest_mem : ∀ q ∈ qrest, q.Prime ∧ (q ∈ rest ∨ TAIL ≤ q) := by
          intro q hq
          have hmem := hqs q (List.mem_cons_of_mem _ hq)
          refine ⟨hmem.1, ?_⟩
          rcases hmem.2 with hm | hg
          · rcases List.mem_cons.mp hm with rfl | hr
            · exfalso; exact (lt_irrefl q) (hq0_lt q hq)
            · exact Or.inl hr
          · exact Or.inr hg
        have hp_prime : q0.Prime := (hqs q0 (by simp)).1
        have hcop_q0 : cur_n.Coprime q0 := hcop q0 (by simp)
        have hsig_nxt : sigma 1 (cur_n * q0) = cur_s * (q0 + 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop_q0, hcs,
            sigma_one_apply_prime hp_prime]
        have hmul_nxt : cur_n * q0 * qrest.prod = n := by
          simpa [List.prod_cons, mul_assoc] using hmul
        have hsig_rem : cur_s * (q0 + 1) * (qrest.map (· + 1)).prod = sigma 1 n := by
          simpa [List.map_cons, List.prod_cons, mul_assoc] using hsig
        have hqrest_prod_gt1 : 1 < qrest.prod := by
          cases qrest with
          | nil => simp at hqrest_len
          | cons q1 qr =>
            have hq1 : 2 ≤ q1 := (hqrest_mem q1 (by simp)).1.two_le
            have hqr : 1 ≤ qr.prod := List.prod_pos fun x hx =>
              (hqrest_mem x (List.mem_cons_of_mem _ hx)).1.pos
            simp only [List.prod_cons]
            nlinarith
        have hnxt_pos : 0 < cur_n * q0 := Nat.mul_pos hcnpos hp_prime.pos
        have hnxt_prop : cur_n * q0 ∈ n.properDivisors := by
          apply Nat.mem_properDivisors.mpr
          refine ⟨⟨qrest.prod, hmul_nxt.symm⟩, ?_⟩
          rw [← hmul_nxt]
          exact lt_mul_of_one_lt_right hnxt_pos hqrest_prod_gt1
        have hnxt_def : cur_s * (q0 + 1) < 2 * (cur_n * q0) := by
          rw [← hsig_nxt]
          exact deficient_sigma hnxt_pos.ne' (hdef _ hnxt_prop)
        have hnot_ge : ¬ (2 * (cur_n * q0) ≤ cur_s * (q0 + 1)) := by omega
        rw [if_neg hnot_ge] at hbranch
        have hcop_nxt : ∀ q ∈ qrest, (cur_n * q0).Coprime q := by
          intro q hq
          refine Nat.Coprime.mul_left (hcop q (List.mem_cons_of_mem _ hq)) ?_
          exact (Nat.coprime_primes hp_prime (hqrest_mem q hq).1).mpr
            (ne_of_lt (hq0_lt q hq))
        exact hsub rest qrest (cur_n * q0) (cur_s * (q0 + 1)) q0 hqrest_len hqrest_sort
          hq0_lt hqrest_mem hrest_sort hrest_bounds hnxt_pos hmul_nxt hsig_rem
          hsig_nxt hcop_nxt hnxt_def hbranch
      · have hq0_gt : p < q0 := lt_of_le_of_ne hq0_ge (Ne.symm heq)
        have hqs_rest : ∀ q ∈ q0 :: qrest, q.Prime ∧ (q ∈ rest ∨ TAIL ≤ q) := by
          intro q hq
          have hmem := hqs q hq
          refine ⟨hmem.1, ?_⟩
          rcases hmem.2 with hm | hg
          · rcases List.mem_cons.mp hm with rfl | hr
            · exfalso
              rcases List.mem_cons.mp hq with rfl | hqr
              · exact heq rfl
              · have := (List.pairwise_cons.mp hqsort).1 q hqr
                omega
            · exact Or.inl hr
          · exact Or.inr hg
        exact ih (q0 :: qrest) cur_n cur_s prev hlen hqsort hprev hqs_rest hrest_sort
          hrest_bounds hcnpos hmul hsig hcs hcop hlt hnext

private lemma search_sound {allowedE : List ℕ} {n E : ℕ}
    (hn : n < LIMIT) (hab : 2 * n < sigma 1 n) (hE : sigma 1 n = 2 * n + E)
    (hEmem : E ∈ allowedE) (hEle : E ≤ 22)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ (k : ℕ) (ps qs : List ℕ) (cur_n cur_s prev : ℕ),
      1 ≤ k → k ≤ 8 →
      qs.length = k →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, prev < q) →
      (∀ q ∈ qs, q.Prime ∧ (q ∈ ps ∨ TAIL ≤ q)) →
      ps.Pairwise (· < ·) →
      (∀ x ∈ ps, 0 < x ∧ x < TAIL) →
      0 < cur_n →
      cur_n * qs.prod = n →
      cur_s * (qs.map (· + 1)).prod = sigma 1 n →
      sigma 1 cur_n = cur_s →
      (∀ q ∈ qs, cur_n.Coprime q) →
      cur_s < 2 * cur_n →
      search allowedE k ps cur_n cur_s prev = true → False := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hk; omega
  | succ k' ih =>
    cases k' with
    | zero =>
      intro ps qs cur_n cur_s prev _ _ hlen _ hprev hqs _ _ _ hmul hsig _ _ hlt hok
      cases qs with
      | nil => simp at hlen
      | cons q rest =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hmul hsig
          simp only [search, List.all_eq_true] at hok
          have hcheck := hok E hEmem
          have hD : 0 < 2 * cur_n - cur_s := by omega
          have hqp : 0 < q := (hqs q (by simp)).1.pos
          have heq : (2 * cur_n - cur_s) * q + E = cur_s := by
            have : cur_s * (q + 1) = 2 * (cur_n * q) + E := by rw [hsig, hmul, hE]
            zify [hlt.le]
            linarith
          have hE_lt : ¬ cur_s ≤ E := by
            have : 0 < (2 * cur_n - cur_s) * q := Nat.mul_pos hD hqp
            omega
          simp only [if_neg hE_lt, Bool.or_eq_true, decide_eq_true_eq] at hcheck
          have hsub : cur_s - E = (2 * cur_n - cur_s) * q := by omega
          have hmod : (cur_s - E) % (2 * cur_n - cur_s) = 0 := by
            rw [hsub, Nat.mul_mod_right]
          have hdiv : (cur_s - E) / (2 * cur_n - cur_s) = q := by
            rw [hsub, Nat.mul_div_cancel_left q hD]
          rw [hdiv] at hcheck
          have hprev_q : prev < q := hprev q (by simp)
          rcases hcheck with (h1 | h2) | h3
          · exact h1 hmod
          · rw [hmul] at h2; omega
          · omega
    | succ r =>
      intro ps qs cur_n cur_s prev _ hkle hlen hqsort hprev hqs hpsort hplt hcnpos hmul hsig hcs hcop hlt hok
      have hmin_ge : ∀ q ∈ qs, ps.headD TAIL ≤ q := fun q hq =>
        headD_le_of_mem_or_ge hpsort hplt (hqs q hq).2
      have hmin_pos : 0 < ps.headD TAIL := headD_pos hplt
      have ⟨h1, h2⟩ := prune_by_bound hn hab hmin_pos hmin_ge hmul hsig
      rw [hlen] at h1 h2
      simp only [search, if_neg h1, if_neg h2] at hok
      set T := ceilRoot ((LIMIT - 1) / cur_n) (r + 2)
      have hnot_amgm : ¬ (decide (0 < T) && decide (LIMIT ≤ cur_n * T ^ (r + 2)) &&
          decide ((2 * cur_n * ps.headD TAIL ^ (r + 2) + 22) * T ^ (r + 2) <
            cur_s * (T + 1) ^ (r + 2) * ps.headD TAIL ^ (r + 2))) = true := by
        intro ham
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ham
        obtain ⟨⟨hTpos, hTlim⟩, hTgap⟩ := ham
        have hqs_le_T : qs.prod * 1 ^ qs.length ≤ T ^ qs.length := by
          rw [one_pow, mul_one, hlen]
          have hmul_lt : cur_n * qs.prod < cur_n * T ^ (r + 2) := by
            rw [hmul]; exact lt_of_lt_of_le hn hTlim
          exact (Nat.lt_of_mul_lt_mul_left hmul_lt).le
        have hqs_pos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs q hq).1.pos
        have hamgm := prod_one_add_ge_list qs (by omega) hqs_pos hTpos hqs_le_T
        rw [hlen] at hamgm
        have hmin_le : ps.headD TAIL ^ (r + 2) ≤ qs.prod := by
          rw [← hlen]; exact list_prod_ge_pow hmin_ge
        have hPpos : 0 < qs.prod := List.prod_pos hqs_pos
        have hcomb : cur_s * (T + 1) ^ (r + 2) * ps.headD TAIL ^ (r + 2) * qs.prod ≤
            (2 * cur_n * ps.headD TAIL ^ (r + 2) + 22) * T ^ (r + 2) * qs.prod := by
          have hsig_le : cur_s * (qs.map (· + 1)).prod ≤ 2 * cur_n * qs.prod + 22 := by
            rw [hsig, hE, ← hmul]
            have : 2 * (cur_n * qs.prod) = 2 * cur_n * qs.prod := by ring
            omega
          calc
            cur_s * (T + 1) ^ (r + 2) * ps.headD TAIL ^ (r + 2) * qs.prod
                = cur_s * ps.headD TAIL ^ (r + 2) * (qs.prod * (T + 1) ^ (r + 2)) := by ring
            _ ≤ cur_s * ps.headD TAIL ^ (r + 2) * (T ^ (r + 2) * (qs.map (· + 1)).prod) :=
                  Nat.mul_le_mul_left _ hamgm
            _ = T ^ (r + 2) * ps.headD TAIL ^ (r + 2) * (cur_s * (qs.map (· + 1)).prod) := by ring
            _ ≤ T ^ (r + 2) * ps.headD TAIL ^ (r + 2) * (2 * cur_n * qs.prod + 22) :=
                  Nat.mul_le_mul_left _ hsig_le
            _ = (2 * cur_n * ps.headD TAIL ^ (r + 2) * qs.prod + 22 * ps.headD TAIL ^ (r + 2)) *
                  T ^ (r + 2) := by ring
            _ ≤ (2 * cur_n * ps.headD TAIL ^ (r + 2) * qs.prod + 22 * qs.prod) * T ^ (r + 2) := by
                  have : 22 * ps.headD TAIL ^ (r + 2) ≤ 22 * qs.prod := Nat.mul_le_mul_left 22 hmin_le
                  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left this _)
            _ = (2 * cur_n * ps.headD TAIL ^ (r + 2) + 22) * T ^ (r + 2) * qs.prod := by ring
        have hcancel := Nat.le_of_mul_le_mul_right hcomb hPpos
        omega
      rw [if_neg hnot_amgm] at hok
      exact searchLoop_sound hn hab hdef
        (fun rest qrest nxt_n nxt_s p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
          ih rest qrest nxt_n nxt_s p (by omega) (by omega) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
        ps qs cur_n cur_s prev hlen hqsort hprev hqs hpsort hplt hcnpos hmul hsig hcs hcop hlt hok

private structure Holds (p : Prop) : Type where
  out : p

set_option maxHeartbeats 0 in
private def ok_e6 : Holds (search [2, 22] 8 validPrimes (3 ^ 6 * 5 ^ 2) (1093 * 31) 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def ok_e5 : Holds (search [2, 22] 8 validPrimes (3 ^ 5 * 5 ^ 2) (364 * 31) 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private def ok_e4 : Holds (search [2] 8 validPrimes (3 ^ 4 * 5 ^ 2) (121 * 31) 0 = true) :=
  ⟨by decide +kernel⟩

/- ### Section 5: Putting everything together for H2 -/

private lemma prime_ge_37_of_constraints {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p)
    (h31 : p ≠ 31) (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) : 37 ≤ p := by
  by_contra! hlt
  have hdec : ∀ i : Fin 37, i.val.Prime → 17 ≤ i.val → i.val ≠ 31 →
      i.val % 3 = 1 → i.val % 5 ≠ 4 → False := by decide
  exact hdec ⟨p, hlt⟩ hp h17 h31 h3 h5

private lemma prime_le_29_or_ge_37 {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) (h31 : p ≠ 31) :
    p ≤ 29 ∨ 37 ≤ p := by
  by_contra! h
  have hdec : ∀ i : Fin 37, i.val.Prime → 17 ≤ i.val → i.val ≠ 31 → 29 < i.val → False := by decide
  exact hdec ⟨p, h.2⟩ hp h17 h31 h.1

set_option maxHeartbeats 2000000 in
theorem main_proof (n : ℕ) (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcard : n.primeFactors.card = 10) (h3e : 4 ≤ n.factorization 3) (h5d : 5 ∣ n)
    (hE_mem : sigma 1 n - 2 * n ∈ ([2, 22, 26, 34, 38] : List ℕ)) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  generalize hE_def : sigma 1 n - 2 * n = E at hE_mem
  have hE_eq : sigma 1 n = 2 * n + E := by omega
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h3d : 3 ∣ n := (hp3.pow_dvd_iff_le_factorization hn0).2 (by omega) |> dvd_trans (by decide : 3 ∣ 3 ^ 1)
  have h3_ndvd_E : ¬ 3 ∣ E := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE_mem
    rcases hE_mem with h | h | h | h | h <;> rw [h] <;> decide
  have h5_ndvd_E : ¬ 5 ∣ E := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE_mem
    rcases hE_mem with h | h | h | h | h <;> rw [h] <;> decide
  have h3_ndvd_sig : ¬ 3 ∣ sigma 1 n := by
    intro h
    apply h3_ndvd_E
    have h2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right h3d 2
    rw [← hE_def]
    exact Nat.dvd_sub h h2n
  have h5_ndvd_sig : ¬ 5 ∣ sigma 1 n := by
    intro h
    apply h5_ndvd_E
    have h2n : 5 ∣ 2 * n := dvd_mul_of_dvd_right h5d 2
    rw [← hE_def]
    exact Nat.dvd_sub h h2n
  have h5e_even : Even (n.factorization 5) := by
    rcases Nat.even_or_odd (n.factorization 5) with he | hodd
    · exact he
    · exfalso
      exact h3_ndvd_sig ((sigma_five_pow_mod_three_of_odd hodd).trans
        (sigma_prime_pow_dvd hn0 hp5))
  have h5e_ge1 : 1 ≤ n.factorization 5 := (hp5.dvd_iff_one_le_factorization hn0).mp h5d
  have h5e : 2 ≤ n.factorization 5 := by
    obtain ⟨k, hk⟩ := h5e_even
    omega
  have h81_dvd : 81 ∣ n := (hp3.pow_dvd_iff_le_factorization hn0).2 h3e
  have h25_dvd : 25 ∣ n := (hp5.pow_dvd_iff_le_factorization hn0).2 h5e
  have h2025_dvd : 2025 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h81_dvd h25_dvd
  have h2025_lt : 2025 < n := by
    have hcard2025 : (2025 : ℕ).primeFactors.card = 2 := by
      rw [show (2025 : ℕ) = 3 ^ 4 * 5 ^ 2 by decide]
      exact primeFactors_card_two hp3 hp5 (by decide) (by decide) (by decide)
    have hmem := proper_divisor_of_card_lt (by decide : 0 < 2025) h2025_dvd (by omega)
    exact (Nat.mem_properDivisors.mp hmem).2
  -- Eliminate E ∈ {26, 34, 38} directly via {1, 25}, {9, 25}, {1, 3, 9, 25}
  have h9_dvd : 9 ∣ n := dvd_trans (by decide : 9 ∣ 81) h81_dvd
  by_cases hE26 : E = 26
  · apply pseudoperfect_of_excess ha (T := {1, 25})
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, lt_trans (by decide) h2025_lt⟩
      · exact Nat.mem_properDivisors.mpr ⟨h25_dvd, lt_trans (by decide) h2025_lt⟩
    · rw [hE_def, hE26]; simp
  by_cases hE34 : E = 34
  · apply pseudoperfect_of_excess ha (T := {9, 25})
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨h9_dvd, lt_trans (by decide) h2025_lt⟩
      · exact Nat.mem_properDivisors.mpr ⟨h25_dvd, lt_trans (by decide) h2025_lt⟩
    · rw [hE_def, hE34]; simp
  by_cases hE38 : E = 38
  · apply pseudoperfect_of_excess ha (T := {1, 3, 9, 25})
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, lt_trans (by decide) h2025_lt⟩
      · exact Nat.mem_properDivisors.mpr ⟨h3d, lt_trans (by decide) h2025_lt⟩
      · exact Nat.mem_properDivisors.mpr ⟨h9_dvd, lt_trans (by decide) h2025_lt⟩
      · exact Nat.mem_properDivisors.mpr ⟨h25_dvd, lt_trans (by decide) h2025_lt⟩
    · rw [hE_def, hE38]; simp
  -- Remaining cases: E = 2 or E = 22! We derive False once.
  have hE_or : E = 2 ∨ E = 22 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE_mem
    rcases hE_mem with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hE26 h).elim
    · exact (hE34 h).elim
    · exact (hE38 h).elim
  suffices hfalse : False from hfalse.elim
  · have hEle : E ≤ 22 := by rcases hE_or with h | h <;> omega
    -- Eliminate 7 | n
    have h7_ndvd : ¬ 7 ∣ n := by
      intro h7
      have hdvd : 14175 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2025_dvd h7
      have hpf14175 : (14175 : ℕ).primeFactors = {3, 5, 7} := by
        rw [show (14175 : ℕ) = 3 ^ 4 * (5 ^ 2 * 7 ^ 1) by decide]
        exact primeFactors_three hp3 hp5 (by decide) (by decide) (by decide) (by decide)
      have hprop := proper_divisor_of_card_lt (by decide : 0 < 14175) hdvd
        (by rw [hpf14175, hcard]; decide)
      have hdef := deficient_sigma (by decide : (14175 : ℕ) ≠ 0) (hprim _ hprop)
      have hval : sigma 1 14175 = 30008 := by
        rw [show (14175 : ℕ) = 3 ^ 4 * (5 ^ 2 * 7) by decide,
          isMultiplicative_sigma.map_mul_of_coprime (by decide),
          isMultiplicative_sigma.map_mul_of_coprime (by decide),
          sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp5,
          sigma_one_apply_prime (by decide : Nat.Prime 7)]
        decide
      omega
    -- Eliminate 11 | n
    have h11_ndvd : ¬ 11 ∣ n := by
      intro h11
      have hp11 : Nat.Prime 11 := by decide
      have he11_1 : 1 ≤ n.factorization 11 := (hp11.dvd_iff_one_le_factorization hn0).mp h11
      have he11_ne1 : n.factorization 11 ≠ 1 := by
        intro h1
        have hsd := sigma_prime_pow_dvd hn0 hp11
        rw [h1, pow_one, sigma_one_apply_prime hp11] at hsd
        exact h3_ndvd_sig (dvd_trans (by decide : 3 ∣ 11 + 1) hsd)
      have h121 : 121 ∣ n := show 11 ^ 2 ∣ n from
        (hp11.pow_dvd_iff_le_factorization hn0).2 (by omega)
      have hdvd : 245025 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2025_dvd h121
      have hpf245025 : (245025 : ℕ).primeFactors = {3, 5, 11} := by
        rw [show (245025 : ℕ) = 3 ^ 4 * (5 ^ 2 * 11 ^ 2) by decide]
        exact primeFactors_three hp3 hp5 hp11 (by decide) (by decide) (by decide)
      have hprop := proper_divisor_of_card_lt (by decide : 0 < 245025) hdvd
        (by rw [hpf245025, hcard]; decide)
      have hdef := deficient_sigma (by decide : (245025 : ℕ) ≠ 0) (hprim _ hprop)
      have hval : sigma 1 245025 = 498883 := by
        rw [show (245025 : ℕ) = 3 ^ 4 * (5 ^ 2 * 11 ^ 2) by decide,
          isMultiplicative_sigma.map_mul_of_coprime (by decide),
          isMultiplicative_sigma.map_mul_of_coprime (by decide),
          sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp5,
          sigma_one_apply_prime_pow hp11]
        decide
      omega
    -- Eliminate 13 | n
    have h13_ndvd : ¬ 13 ∣ n := by
      intro h13
      have hp13 : Nat.Prime 13 := by decide
      have h26325 : 26325 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2025_dvd h13
      let T := ((n.primeFactors.erase 3).erase 5).erase 13
      have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp3, h3d, hn0⟩
      have h5m : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp5, h5d, hn0⟩⟩
      have h13m : 13 ∈ (n.primeFactors.erase 3).erase 5 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp13, h13, hn0⟩⟩⟩
      have hTcard : T.card = 7 := by
        simp only [T, Finset.card_erase_of_mem h13m, Finset.card_erase_of_mem h5m,
          Finset.card_erase_of_mem h3m, hcard]
      have hpf26325 : (26325 : ℕ).primeFactors = {3, 5, 13} := by
        rw [show (26325 : ℕ) = 3 ^ 4 * (5 ^ 2 * 13 ^ 1) by decide]
        exact primeFactors_three hp3 hp5 hp13 (by decide) (by decide) (by decide)
      have hTge : ∀ q ∈ T, 387 ≤ q := by
        intro q hq
        have hq_ne13 : q ≠ 13 := (Finset.mem_erase.mp hq).1
        have hq_e5 := (Finset.mem_erase.mp hq).2
        have hq_ne5 : q ≠ 5 := (Finset.mem_erase.mp hq_e5).1
        have hq_e3 := (Finset.mem_erase.mp hq_e5).2
        have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq_e3).1
        have hq_pf := (Finset.mem_erase.mp hq_e3).2
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
        have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_pf
        have hcop_q : Nat.Coprime 26325 q := by
          rw [show (26325 : ℕ) = 3 ^ 4 * (5 ^ 2 * 13) by decide]
          refine Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hqp).mpr hq_ne3.symm).pow_left 4) ?_
          exact Nat.Coprime.mul_left (((Nat.coprime_primes hp5 hqp).mpr hq_ne5.symm).pow_left 2)
            ((Nat.coprime_primes hp13 hqp).mpr hq_ne13.symm)
        have hdvd : 26325 * q ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_q h26325 hqd
        have hpf_card : (26325 * q).primeFactors.card = 4 := by
          rw [Nat.primeFactors_mul (by decide) hqp.ne_zero, hqp.primeFactors,
            Finset.card_union_of_disjoint]
          · rw [hpf26325, Finset.card_singleton]; decide
          · simp only [Finset.disjoint_singleton_right, hpf26325]
            simp [hq_ne3, hq_ne5, hq_ne13]
        have hprop := proper_divisor_of_card_lt (Nat.mul_pos (by decide) hqp.pos) hdvd (by omega)
        have hdef := deficient_sigma (Nat.mul_pos (by decide) hqp.pos).ne' (hprim _ hprop)
        have hsig_26325 : sigma 1 26325 = 52514 := by
          rw [show (26325 : ℕ) = 3 ^ 4 * (5 ^ 2 * 13) by decide,
            isMultiplicative_sigma.map_mul_of_coprime (by decide),
            isMultiplicative_sigma.map_mul_of_coprime (by decide),
            sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp5,
            sigma_one_apply_prime hp13]
          decide
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_q, hsig_26325,
          sigma_one_apply_prime hqp] at hdef
        omega
      have hTcop : Nat.Coprime 26325 (∏ q ∈ T, q) := by
        refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
        have hq_ne13 : q ≠ 13 := (Finset.mem_erase.mp hq).1
        have hq_e5 := (Finset.mem_erase.mp hq).2
        have hq_ne5 : q ≠ 5 := (Finset.mem_erase.mp hq_e5).1
        have hq_e3 := (Finset.mem_erase.mp hq_e5).2
        have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq_e3).1
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_e3).2
        rw [show (26325 : ℕ) = 3 ^ 4 * (5 ^ 2 * 13) by decide]
        refine Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hqp).mpr hq_ne3.symm).pow_left 4) ?_
        exact Nat.Coprime.mul_left (((Nat.coprime_primes hp5 hqp).mpr hq_ne5.symm).pow_left 2)
          ((Nat.coprime_primes hp13 hqp).mpr hq_ne13.symm)
      have hTprod_dvd : (∏ q ∈ T, q) ∣ n := by
        refine Finset.prod_primes_dvd n ?_ ?_
        · intro q hq
          exact (Nat.prime_of_mem_primeFactors
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2).2).prime
        · intro q hq
          exact Nat.dvd_of_mem_primeFactors
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2).2
      have hprod_le : 387 ^ 7 ≤ ∏ q ∈ T, q := by
        calc 387 ^ 7 = ∏ _q ∈ T, 387 := by rw [Finset.prod_const, hTcard]
          _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod' hTge
      have hfull_dvd : 26325 * (∏ q ∈ T, q) ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd hTcop h26325 hTprod_dvd
      have hle_n : 26325 * 387 ^ 7 ≤ n :=
        (Nat.mul_le_mul_left 26325 hprod_le).trans (Nat.le_of_dvd ha.pos hfull_dvd)
      have hboom : 10 ^ 21 < 26325 * 387 ^ 7 := by norm_num
      exact absurd (lt_trans hn hboom) (not_lt.mpr hle_n)
    -- Define S = n.primeFactors \ {3, 5} (8 primes, all ≥ 17)
    let S := (n.primeFactors.erase 3).erase 5
    have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp3, h3d, hn0⟩
    have h5m : 5 ∈ n.primeFactors.erase 3 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp5, h5d, hn0⟩⟩
    have hScard : S.card = 8 := by
      simp only [S, Finset.card_erase_of_mem h5m, Finset.card_erase_of_mem h3m, hcard]
    have hSsub : S ⊆ n.primeFactors := (Finset.erase_subset 5 _).trans (Finset.erase_subset 3 _)
    have hSge17 : ∀ p ∈ S, 17 ≤ p := by
      intro p hp
      have hp_ne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
      have hp_e3 := (Finset.mem_erase.mp hp).2
      have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp_e3).1
      have hp_pf := (Finset.mem_erase.mp hp_e3).2
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
      have hp_ne2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hpd)
      have hp_ne7 : p ≠ 7 := fun h => h7_ndvd (h ▸ hpd)
      have hp_ne11 : p ≠ 11 := fun h => h11_ndvd (h ▸ hpd)
      have hp_ne13 : p ≠ 13 := fun h => h13_ndvd (h ▸ hpd)
      by_contra! hlt
      have hge2 : 2 ≤ p := hpp.two_le
      interval_cases p <;>
        first
        | exact absurd rfl hp_ne2
        | exact absurd rfl hp_ne3
        | exact absurd rfl hp_ne5
        | exact absurd rfl hp_ne7
        | exact absurd rfl hp_ne11
        | exact absurd rfl hp_ne13
        | norm_num at hpp
    -- Factorization split: n = 3^e3 * 5^e5 * ∏_{p ∈ S} p^{e_p}
    have hpf_split : n.primeFactors = insert 3 (insert 5 S) := by
      ext p
      simp only [S, Finset.mem_insert, Finset.mem_erase]
      by_cases h3p : p = 3
      · subst h3p; simp [h3m]
      by_cases h5p : p = 5
      · subst h5p; simp [Nat.mem_primeFactors.mpr ⟨hp5, h5d, hn0⟩]
      simp [h3p, h5p]
    have h3_not_in : 3 ∉ insert 5 S := by
      simp only [S, Finset.mem_insert, Finset.mem_erase]; omega
    have h5_not_in : 5 ∉ S := by
      simp only [S, Finset.mem_erase]; omega
    have hn_split : (3 ^ n.factorization 3 * 5 ^ n.factorization 5) *
        (∏ p ∈ S, p ^ n.factorization p) = n := by
      have h := Nat.prod_primeFactors_pow_factorization hn0
      rw [hpf_split, Finset.prod_insert h3_not_in, Finset.prod_insert h5_not_in] at h
      simpa only [mul_assoc] using h.symm
    have h35_cop_S : Nat.Coprime (3 ^ n.factorization 3 * 5 ^ n.factorization 5)
        (∏ p ∈ S, p ^ n.factorization p) := by
      have h35_sub : ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h3m
        · exact Nat.mem_primeFactors.mpr ⟨hp5, h5d, hn0⟩
      have hdisj : Disjoint ({3, 5} : Finset ℕ) S := by
        rw [Finset.disjoint_left]
        intro p hp hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h3_not_in (Finset.mem_insert_of_mem hpS)
        · exact h5_not_in hpS
      have h := coprime_finset_prod_pow h35_sub hSsub hdisj
      rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)] at h
      exact h
    have hn_lo : 10 ^ 10 ≤ n := by
      have h1 : 17 ^ 8 ≤ ∏ p ∈ S, p := by
        calc 17 ^ 8 = ∏ _p ∈ S, 17 := by rw [Finset.prod_const, hScard]
          _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' hSge17
      have h2 : ∏ p ∈ S, p ≤ ∏ p ∈ S, p ^ n.factorization p := prod_le_prod_pow hSsub
      have h3 : 2025 ≤ 3 ^ n.factorization 3 * 5 ^ n.factorization 5 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h3e)
          (Nat.pow_le_pow_right (by decide : 0 < 5) h5e)
      have h4 : 2025 * 17 ^ 8 ≤ n :=
        (Nat.mul_le_mul h3 (h1.trans h2)).trans_eq hn_split
      have h5 : 10 ^ 10 ≤ 2025 * 17 ^ 8 := by norm_num
      exact h5.trans h4
    have hsig_35 : sigma 1 (3 ^ n.factorization 3 * 5 ^ n.factorization 5) =
        sigma 1 (3 ^ n.factorization 3) * sigma 1 (5 ^ n.factorization 5) :=
      isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow _ _)
    -- Eliminate 4 ≤ n.factorization 5
    have h5e_lt4 : n.factorization 5 < 4 := by
      by_contra! h5ge4
      have h3_rat : 121 * 3 ^ n.factorization 3 ≤ 81 * sigma 1 (3 ^ n.factorization 3) := by
        have h := sigma_pow_mono hp3 h3e
        have hv : sigma 1 (3 ^ 4) = 121 := by rw [sigma_one_apply_prime_pow hp3]; decide
        rw [hv] at h; simpa [mul_comm] using h
      have h5_rat : 781 * 5 ^ n.factorization 5 ≤ 625 * sigma 1 (5 ^ n.factorization 5) := by
        have h := sigma_pow_mono hp5 h5ge4
        have hv : sigma 1 (5 ^ 4) = 781 := by rw [sigma_one_apply_prime_pow hp5]; decide
        rw [hv] at h; simpa [mul_comm] using h
      have hrat : (121 * 781) * (3 ^ n.factorization 3 * 5 ^ n.factorization 5) ≤
          (81 * 625) * sigma 1 (3 ^ n.factorization 3 * 5 ^ n.factorization 5) := by
        rw [hsig_35]
        calc
          (121 * 781) * (3 ^ n.factorization 3 * 5 ^ n.factorization 5)
              = (121 * 3 ^ n.factorization 3) * (781 * 5 ^ n.factorization 5) := by ring
          _ ≤ (81 * sigma 1 (3 ^ n.factorization 3)) * (625 * sigma 1 (5 ^ n.factorization 5)) :=
              Nat.mul_le_mul h3_rat h5_rat
          _ = (81 * 625) * (sigma 1 (3 ^ n.factorization 3) * sigma 1 (5 ^ n.factorization 5)) := by ring
      have hm_ge : 50625 ≤ 3 ^ n.factorization 3 * 5 ^ n.factorization 5 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h3e)
          (Nat.pow_le_pow_right (by decide : 0 < 5) h5ge4)
      exact amgm_elim hn hE_eq hEle hSsub (by rw [hScard])
        (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
        hn_split h35_cop_S (num := 121 * 781) (den := 81 * 625) (mult := 1) (a := 1) (b := 110)
        (nlo := 10 ^ 10) (by decide) hn_lo hrat
        (by rw [one_mul]; exact (Nat.mul_le_mul_left _ (prod_le_prod_pow hSsub)).trans_eq hn_split)
        (by
          rw [hScard, one_mul, one_pow, mul_one]
          exact (by dsimp only [LIMIT]; norm_num : LIMIT ≤ 50625 * 110 ^ 8).trans
            (Nat.mul_le_mul_right _ hm_ge))
        (by rw [hScard]; norm_num)
    have h5e_eq2 : n.factorization 5 = 2 := by
      obtain ⟨k, hk⟩ := h5e_even
      omega
    -- Now 31 = sigma(5^2) | sigma(n) = 2n + E, and 31 ∤ E => 31 ∤ n
    have h31_ndvd : ¬ 31 ∣ n := by
      intro h31
      have h31_sig : 31 ∣ sigma 1 n := by
        have hsd := sigma_prime_pow_dvd hn0 hp5
        rw [h5e_eq2] at hsd
        have hv : sigma 1 (5 ^ 2) = 31 := by rw [sigma_one_apply_prime_pow hp5]; decide
        rwa [hv] at hsd
      have h31_E : 31 ∣ E := by
        have h2n : 31 ∣ 2 * n := dvd_mul_of_dvd_right h31 2
        rw [← hE_def]
        exact Nat.dvd_sub h31_sig h2n
      rcases hE_or with h | h <;> rw [h] at h31_E <;> revert h31_E <;> decide
    -- Eliminate 8 ≤ n.factorization 3
    have h3e_lt8 : n.factorization 3 < 8 := by
      by_contra! h3ge8
      have h3_rat : 9841 * 3 ^ n.factorization 3 ≤ 6561 * sigma 1 (3 ^ n.factorization 3) := by
        have h := sigma_pow_mono hp3 h3ge8
        have hv : sigma 1 (3 ^ 8) = 9841 := by rw [sigma_one_apply_prime_pow hp3]; decide
        rw [hv] at h; simpa [mul_comm] using h
      have h5_rat : 31 * 5 ^ n.factorization 5 ≤ 25 * sigma 1 (5 ^ n.factorization 5) := by
        rw [h5e_eq2]
        have hv : sigma 1 (5 ^ 2) = 31 := by rw [sigma_one_apply_prime_pow hp5]; decide
        rw [hv]; decide
      have hrat : (9841 * 31) * (3 ^ n.factorization 3 * 5 ^ n.factorization 5) ≤
          (6561 * 25) * sigma 1 (3 ^ n.factorization 3 * 5 ^ n.factorization 5) := by
        rw [hsig_35]
        calc
          (9841 * 31) * (3 ^ n.factorization 3 * 5 ^ n.factorization 5)
              = (9841 * 3 ^ n.factorization 3) * (31 * 5 ^ n.factorization 5) := by ring
          _ ≤ (6561 * sigma 1 (3 ^ n.factorization 3)) * (25 * sigma 1 (5 ^ n.factorization 5)) :=
              Nat.mul_le_mul h3_rat h5_rat
          _ = (6561 * 25) * (sigma 1 (3 ^ n.factorization 3) * sigma 1 (5 ^ n.factorization 5)) := by ring
      have hm_ge : 164025 ≤ 3 ^ n.factorization 3 * 5 ^ n.factorization 5 := by
        rw [h5e_eq2]
        exact show 3 ^ 8 * 5 ^ 2 ≤ 3 ^ n.factorization 3 * 5 ^ 2 from
          Nat.mul_le_mul_right (5 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 3) h3ge8)
      exact amgm_elim hn hE_eq hEle hSsub (by rw [hScard])
        (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
        hn_split h35_cop_S (num := 9841 * 31) (den := 6561 * 25) (mult := 1) (a := 1) (b := 105)
        (nlo := 10 ^ 10) (by decide) hn_lo hrat
        (by rw [one_mul]; exact (Nat.mul_le_mul_left _ (prod_le_prod_pow hSsub)).trans_eq hn_split)
        (by
          rw [hScard, one_mul, one_pow, mul_one]
          exact (by dsimp only [LIMIT]; norm_num : LIMIT ≤ 164025 * 105 ^ 8).trans
            (Nat.mul_le_mul_right _ hm_ge))
        (by rw [hScard]; norm_num)
    -- Eliminate n.factorization 3 = 7 (since 5 | sigma(3^7) = 3280)
    have h3e_ne7 : n.factorization 3 ≠ 7 := by
      intro h7
      have hsd := sigma_prime_pow_dvd hn0 hp3
      rw [h7] at hsd
      have hv : sigma 1 (3 ^ 7) = 3280 := by rw [sigma_one_apply_prime_pow hp3]; decide
      rw [hv] at hsd
      exact h5_ndvd_sig (dvd_trans (by decide : 5 ∣ 3280) hsd)
    -- Eliminate any p ∈ S with 2 ≤ n.factorization p
    have h35_rat : 3751 * (3 ^ n.factorization 3 * 5 ^ n.factorization 5) ≤
        2025 * sigma 1 (3 ^ n.factorization 3 * 5 ^ n.factorization 5) := by
      have h3_rat : 121 * 3 ^ n.factorization 3 ≤ 81 * sigma 1 (3 ^ n.factorization 3) := by
        have h := sigma_pow_mono hp3 h3e
        have hv : sigma 1 (3 ^ 4) = 121 := by rw [sigma_one_apply_prime_pow hp3]; decide
        rw [hv] at h; simpa [mul_comm] using h
      have h5_rat : 31 * 5 ^ n.factorization 5 ≤ 25 * sigma 1 (5 ^ n.factorization 5) := by
        rw [h5e_eq2]
        have hv : sigma 1 (5 ^ 2) = 31 := by rw [sigma_one_apply_prime_pow hp5]; decide
        rw [hv]; decide
      rw [hsig_35]
      calc
        3751 * (3 ^ n.factorization 3 * 5 ^ n.factorization 5)
            = (121 * 3 ^ n.factorization 3) * (31 * 5 ^ n.factorization 5) := by ring
        _ ≤ (81 * sigma 1 (3 ^ n.factorization 3)) * (25 * sigma 1 (5 ^ n.factorization 5)) :=
            Nat.mul_le_mul h3_rat h5_rat
        _ = 2025 * (sigma 1 (3 ^ n.factorization 3) * sigma 1 (5 ^ n.factorization 5)) := by ring
    have hSexp1 : ∀ p ∈ S, n.factorization p = 1 := by
      intro p hpS
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hSsub hpS)
      have hp_ge1 : 1 ≤ n.factorization p :=
        (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors (hSsub hpS))
      by_contra hne1
      have hp_ge2 : 2 ≤ n.factorization p := by omega
      have hp_ge17 : 17 ≤ p := hSge17 p hpS
      have hp_ne31 : p ≠ 31 := fun h => h31_ndvd (h ▸ Nat.dvd_of_mem_primeFactors (hSsub hpS))
      rcases prime_le_29_or_ge_37 hpp hp_ge17 hp_ne31 with hp_le29 | hp_ge37
      · -- Case 17 ≤ p ≤ 29 and 2 ≤ e_p: move p^e_p into cofactor m and apply k = 7 AM-GM!
        let S' := S.erase p
        have hS'sub : S' ⊆ n.primeFactors := (Finset.erase_subset p S).trans hSsub
        have hS'card : S'.card = 7 := by simp [S', Finset.card_erase_of_mem hpS, hScard]
        let m := (3 ^ n.factorization 3 * 5 ^ n.factorization 5) * p ^ n.factorization p
        have hm_mul : m * (∏ q ∈ S', q ^ n.factorization q) = n := by
          dsimp only [m, S']
          rw [mul_assoc, Finset.mul_prod_erase S (fun q => q ^ n.factorization q) hpS]
          exact hn_split
        have hm_cop : Nat.Coprime m (∏ q ∈ S', q ^ n.factorization q) := by
          refine Nat.Coprime.mul_left ?_ ?_
          · exact Nat.coprime_prod_right_iff.mpr fun q hq =>
              (Nat.coprime_prod_right_iff.mp h35_cop_S q (Finset.mem_of_mem_erase hq))
          · refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
            exact ((Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors (hS'sub hq))).mpr
              (Finset.ne_of_mem_erase hq).symm).pow _ _
        have h35_cop_p : Nat.Coprime (3 ^ n.factorization 3 * 5 ^ n.factorization 5) (p ^ n.factorization p) :=
          Nat.coprime_prod_right_iff.mp h35_cop_S p hpS
        have hp_rat : 871 * p ^ n.factorization p ≤ 841 * sigma 1 (p ^ n.factorization p) := by
          have hsq := sigma_pow_ge_two hpp hp_ge2
          have hmon : 871 * p ^ 2 ≤ 841 * (p ^ 2 + p + 1) := by nlinarith
          have h1 : 871 * p ^ 2 * p ^ n.factorization p ≤
              841 * ((p ^ 2 + p + 1) * p ^ n.factorization p) := by
            have := Nat.mul_le_mul_right (p ^ n.factorization p) hmon
            linarith
          have h2 : 841 * ((p ^ 2 + p + 1) * p ^ n.factorization p) ≤
              841 * (p ^ 2 * sigma 1 (p ^ n.factorization p)) := Nat.mul_le_mul_left _ hsq
          have h3 : (871 * p ^ n.factorization p) * p ^ 2 ≤
              (841 * sigma 1 (p ^ n.factorization p)) * p ^ 2 := by linarith
          exact Nat.le_of_mul_le_mul_right h3 (pow_pos hpp.pos 2)
        have hm_rat : (3751 * 871) * m ≤ (2025 * 841) * sigma 1 m := by
          dsimp only [m]
          rw [isMultiplicative_sigma.map_mul_of_coprime h35_cop_p]
          calc
            (3751 * 871) * ((3 ^ n.factorization 3 * 5 ^ n.factorization 5) * p ^ n.factorization p)
                = (3751 * (3 ^ n.factorization 3 * 5 ^ n.factorization 5)) * (871 * p ^ n.factorization p) := by ring
            _ ≤ (2025 * sigma 1 (3 ^ n.factorization 3 * 5 ^ n.factorization 5)) *
                  (841 * sigma 1 (p ^ n.factorization p)) := Nat.mul_le_mul h35_rat hp_rat
            _ = (2025 * 841) * (sigma 1 (3 ^ n.factorization 3 * 5 ^ n.factorization 5) *
                  sigma 1 (p ^ n.factorization p)) := by ring
        have hm_ge : 2025 * 289 ≤ m := by
          have h35_ge : 2025 ≤ 3 ^ n.factorization 3 * 5 ^ n.factorization 5 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h3e)
              (Nat.pow_le_pow_right (by decide : 0 < 5) h5e)
          have hp2_ge : 289 ≤ p ^ n.factorization p := calc
            289 = 17 ^ 2 := by decide
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge17 2
            _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos hp_ge2
          exact Nat.mul_le_mul h35_ge hp2_ge
        exact amgm_elim hn hE_eq hEle hS'sub (by rw [hS'card]; decide)
          (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos hpp.pos _))
          hm_mul hm_cop (num := 3751 * 871) (den := 2025 * 841) (mult := 1) (a := 1) (b := 160)
          (nlo := 10 ^ 10) (by decide) hn_lo hm_rat
          (by rw [one_mul]; exact (Nat.mul_le_mul_left _ (prod_le_prod_pow hS'sub)).trans_eq hm_mul)
          (by
            rw [hS'card, one_mul, one_pow, mul_one]
            exact (by dsimp only [LIMIT]; norm_num : LIMIT ≤ 2025 * 289 * 160 ^ 7).trans
              (Nat.mul_le_mul_right _ hm_ge))
          (by rw [hS'card]; norm_num)
      · -- Case 37 ≤ p and 2 ≤ e_p: extra factor 37 in n!
        have hmult37 : 37 * ((3 ^ n.factorization 3 * 5 ^ n.factorization 5) * ∏ q ∈ S, q) ≤ n := by
          have hSprod : 37 * ∏ q ∈ S, q ≤ ∏ q ∈ S, q ^ n.factorization q := by
            rw [← Finset.mul_prod_erase S (fun q => q) hpS,
              ← Finset.mul_prod_erase S (fun q => q ^ n.factorization q) hpS]
            have h1 : 37 * p ≤ p ^ n.factorization p := calc
              37 * p ≤ p * p := Nat.mul_le_mul_right p hp_ge37
              _ = p ^ 2 := by ring
              _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos hp_ge2
            have h2 := prod_le_prod_pow ((Finset.erase_subset p S).trans hSsub)
            calc
              37 * (p * ∏ q ∈ S.erase p, q) = (37 * p) * ∏ q ∈ S.erase p, q := by ring
              _ ≤ p ^ n.factorization p * ∏ q ∈ S.erase p, q ^ n.factorization q := Nat.mul_le_mul h1 h2
          calc
            37 * ((3 ^ n.factorization 3 * 5 ^ n.factorization 5) * ∏ q ∈ S, q)
                = (3 ^ n.factorization 3 * 5 ^ n.factorization 5) * (37 * ∏ q ∈ S, q) := by ring
            _ ≤ (3 ^ n.factorization 3 * 5 ^ n.factorization 5) * ∏ q ∈ S, q ^ n.factorization q :=
                Nat.mul_le_mul_left _ hSprod
            _ = n := hn_split
        have h35_ge : 2025 ≤ 3 ^ n.factorization 3 * 5 ^ n.factorization 5 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h3e)
            (Nat.pow_le_pow_right (by decide : 0 < 5) h5e)
        exact amgm_elim hn hE_eq hEle hSsub (by rw [hScard])
          (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
          hn_split h35_cop_S (num := 3751) (den := 2025) (mult := 37) (a := 10) (b := 1038)
          (nlo := 10 ^ 10) (by decide) hn_lo h35_rat hmult37
          (by
            rw [hScard]
            have hnum : LIMIT * 10 ^ 8 ≤ 37 * 2025 * 1038 ^ 8 := by dsimp only [LIMIT]; norm_num
            calc LIMIT * 10 ^ 8 ≤ 37 * 2025 * 1038 ^ 8 := hnum
              _ ≤ 37 * (3 ^ n.factorization 3 * 5 ^ n.factorization 5) * 1038 ^ 8 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 37 h35_ge))
          (by rw [hScard]; norm_num)
    -- Now every p ∈ S has factorization 1, so p % 3 = 1, p % 5 ≠ 4, 37 ≤ p
    let qs := S.sort (· ≤ ·)
    have hqs_len : qs.length = 8 := by simp [qs, Finset.length_sort, hScard]
    have hqs_sort : qs.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)
    have hqs_nd : qs.Nodup := Finset.sort_nodup _ _
    have hqs_mem : ∀ p, p ∈ qs ↔ p ∈ S := fun p => Finset.mem_sort _
    have hqs_valid : ∀ q ∈ qs, q.Prime ∧ (q ∈ validPrimes ∨ TAIL ≤ q) := by
      intro q hq
      have hqS := (hqs_mem q).mp hq
      have hqp := Nat.prime_of_mem_primeFactors (hSsub hqS)
      have hqe1 := hSexp1 q hqS
      have hq_sig_dvd : q + 1 ∣ sigma 1 n := by
        have h := sigma_prime_pow_dvd hn0 hqp
        rwa [hqe1, pow_one, sigma_one_apply_prime hqp] at h
      have hq_mod3 : q % 3 = 1 := by
        have hq_ne3 : q ≠ 3 := fun h => h3_not_in (Finset.mem_insert_of_mem (h ▸ hqS))
        have hq_ndvd3 : ¬ 3 ∣ q := fun h => hq_ne3 ((Nat.prime_dvd_prime_iff_eq hp3 hqp).mp h).symm
        have hq1_ndvd3 : ¬ 3 ∣ q + 1 := fun h => h3_ndvd_sig (h.trans hq_sig_dvd)
        omega
      have hq_mod5 : q % 5 ≠ 4 := by
        intro h4
        apply h5_ndvd_sig
        exact (show 5 ∣ q + 1 by omega).trans hq_sig_dvd
      have hq_ne31 : q ≠ 31 := fun h => h31_ndvd (h ▸ Nat.dvd_of_mem_primeFactors (hSsub hqS))
      have hq37 : 37 ≤ q := prime_ge_37_of_constraints hqp (hSge17 q hqS) hq_ne31 hq_mod3 hq_mod5
      exact ⟨hqp, valid_prime_mem_or_ge hqp hq37 hq_mod3 hq_mod5⟩
    have hqs_prod : qs.prod = ∏ p ∈ S, p ^ n.factorization p := by
      rw [← List.map_id qs, list_map_prod_toFinset qs id hqs_nd]
      have hset : qs.toFinset = S := by ext p; simp [hqs_mem]
      rw [hset]
      refine Finset.prod_congr rfl fun p hp => ?_
      simp [hSexp1 p hp]
    have hqs_sig_prod : (qs.map (· + 1)).prod = ∏ p ∈ S, sigma 1 (p ^ n.factorization p) := by
      rw [list_map_prod_toFinset qs (· + 1) hqs_nd]
      have hset : qs.toFinset = S := by ext p; simp [hqs_mem]
      rw [hset]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hSexp1 p hp, pow_one, sigma_one_apply_prime (Nat.prime_of_mem_primeFactors (hSsub hp))]
    have hmul_qs : (3 ^ n.factorization 3 * 5 ^ 2) * qs.prod = n := by
      rw [hqs_prod, ← h5e_eq2]; exact hn_split
    have hsig_qs : sigma 1 (3 ^ n.factorization 3 * 5 ^ 2) * (qs.map (· + 1)).prod = sigma 1 n := by
      rw [hqs_sig_prod, ← h5e_eq2]
      have hprod_sig : ∏ p ∈ S, sigma 1 (p ^ n.factorization p) =
          sigma 1 (∏ p ∈ S, p ^ n.factorization p) := by
        rw [isMultiplicative_sigma.map_prod]
        intro p hp q hq hpq
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hSsub hp))
          (Nat.prime_of_mem_primeFactors (hSsub hq))).mpr hpq).pow _ _
      rw [hprod_sig, ← isMultiplicative_sigma.map_mul_of_coprime h35_cop_S, hn_split]
    have hcop_qs : ∀ q ∈ qs, (3 ^ n.factorization 3 * 5 ^ 2).Coprime q := by
      intro q hq
      have hqS := (hqs_mem q).mp hq
      have h := Nat.coprime_prod_right_iff.mp h35_cop_S q hqS
      rwa [h5e_eq2, hSexp1 q hqS, pow_one] at h
    have hprev0 : ∀ q ∈ qs, 0 < q := fun q hq => (hqs_valid q hq).1.pos
    -- Split on n.factorization 3 ∈ {4, 5, 6}!
    have h3_cases : n.factorization 3 = 4 ∨ n.factorization 3 = 5 ∨ n.factorization 3 = 6 := by
      revert h3e h3e_lt8 h3e_ne7; generalize n.factorization 3 = e; intros; omega
    rcases h3_cases with h4 | h5 | h6
    · -- e3 = 4: 11 | sigma(3^4) = 121 => E ≠ 22 => E = 2
      have hE_eq2 : E = 2 := by
        rcases hE_or with h | h
        · exact h
        · exfalso
          have h11_sig : 11 ∣ sigma 1 n := by
            have hsd := sigma_prime_pow_dvd hn0 hp3
            rw [h4] at hsd
            have hv : sigma 1 (3 ^ 4) = 121 := by rw [sigma_one_apply_prime_pow hp3]; decide
            rw [hv] at hsd
            exact (by decide : 11 ∣ 121).trans hsd
          have h11_2n : 11 ∣ 2 * n := by
            have h2n : 2 * n = sigma 1 n - 22 := by rw [hE_eq, h, Nat.add_sub_cancel]
            rw [h2n]
            exact Nat.dvd_sub h11_sig (by decide : 11 ∣ 22)
          exact h11_ndvd ((Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 11 2)) h11_2n)
      have hsig_val : sigma 1 (3 ^ 4 * 5 ^ 2) = 121 * 31 := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (by decide),
          sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp5]
        decide
      rw [h4] at hmul_qs hsig_qs hcop_qs
      rw [hsig_val] at hsig_qs
      exact search_sound hn hab hE_eq (by simp [hE_eq2] : E ∈ ([2] : List ℕ)) hEle hprim
        8 validPrimes qs (3 ^ 4 * 5 ^ 2) (121 * 31) 0 (by decide) (by decide)
        hqs_len hqs_sort hprev0 hqs_valid validPrimes_sorted validPrimes_bounds
        (by decide) hmul_qs hsig_qs hsig_val hcop_qs (by decide) ok_e4.out
    · -- e3 = 5
      have hsig_val : sigma 1 (3 ^ 5 * 5 ^ 2) = 364 * 31 := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (by decide),
          sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp5]
        decide
      rw [h5] at hmul_qs hsig_qs hcop_qs
      rw [hsig_val] at hsig_qs
      exact search_sound hn hab hE_eq (by simp [hE_or] : E ∈ ([2, 22] : List ℕ)) hEle hprim
        8 validPrimes qs (3 ^ 5 * 5 ^ 2) (364 * 31) 0 (by decide) (by decide)
        hqs_len hqs_sort hprev0 hqs_valid validPrimes_sorted validPrimes_bounds
        (by decide) hmul_qs hsig_qs hsig_val hcop_qs (by decide) ok_e5.out
    · -- e3 = 6
      have hsig_val : sigma 1 (3 ^ 6 * 5 ^ 2) = 1093 * 31 := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (by decide),
          sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp5]
        decide
      rw [h6] at hmul_qs hsig_qs hcop_qs
      rw [hsig_val] at hsig_qs
      exact search_sound hn hab hE_eq (by simp [hE_or] : E ∈ ([2, 22] : List ℕ)) hEle hprim
        8 validPrimes qs (3 ^ 6 * 5 ^ 2) (1093 * 31) 0 (by decide) (by decide)
        hqs_len hqs_sort hprev0 hqs_valid validPrimes_sorted validPrimes_bounds
        (by decide) hmul_qs hsig_qs hsig_val hcop_qs (by decide) ok_e6.out

end OMA.OddWeirdTenExcessFive

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1.H2 :=
  OMA.OddWeirdTenExcessFive.main_proof
