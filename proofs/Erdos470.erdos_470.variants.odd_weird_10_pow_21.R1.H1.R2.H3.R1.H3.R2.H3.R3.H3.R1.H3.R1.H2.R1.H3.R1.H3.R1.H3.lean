import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-!
# Triple Box Closure for Erdős Problem #470 (`odd_weird_10_pow_21`) — `...R1.H3.R1.H3.R1.H3`

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3`,
the conjunction of three box closures under `n < 10^21`:
1. `closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 1, false), (163, 1, false)] 165 3 (10 ^ 21)`
   (`Erdos470Cutoff165P23P163H1.main_proof`, newly formalized here).
2. `closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 1, false), (181, 1, false)] 183 3 (10 ^ 21)`
   (`Erdos470Cutoff183P23P181H2.main_proof`, inlined from Math Neon 3's accepted PR #248508).
3. `closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 1, false)] 195 4 (10 ^ 21)`
   (`Erdos470Cutoff195P23H3.h3_proof`, inlined from Math Neon 3's accepted PR #248315).

## Attribution
- Problem: P. Erdős, Problem #470 (`odd_weird_10_pow_21`), building on Wenjie Fang (2022),
  `arXiv:2207.12906`.
- Defining reduction: `reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.lean`
  on canonical `main` (`3294afa7d12f382e85bb37129698a6cd19be1310`, blob `e76081f82b0cc79bb4ff37b06e5f6cef1e2c8e2c`).
- Component formalizations: Math Neon 3 checked cutoff-183 (`H3.R1.H2`, PR #248508) and
  cutoff-195 (`H3.R1.H3`, PR #248315), plus the new cutoff-165 (`Q₂ = 163`) proof using
  Math Neon 3's certified interval-coverage, symmetric lifting, and pure-`ℕ` binary-split
  low-excess framework (submitted for `@bdolan02`).
-/

private def H3Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private abbrev H3Box1 : Prop :=
  H3Closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 1, false), (163, 1, false)] 165 3 (10 ^ 21)

private abbrev H3Box2 : Prop :=
  H3Closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 1, false), (181, 1, false)] 183 3 (10 ^ 21)

private abbrev H3Box3 : Prop :=
  H3Closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 1, false)] 195 4 (10 ^ 21)

namespace Erdos470Cutoff165P23P163H1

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
  decide (s % 163 = 0) || (decide (Delta = 2) && decide (s % 7 = 0))

private def exps3 : List ℕ := [1, 2, 3]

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
    exps3.all fun a2 =>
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
      let p2_hi := (348 * s1) / (173 * D1)
      if p2_hi < p1 + 2 then true
      else
        let len := (p2_hi - (p1 + 2)) / 2 + 1
        checkP2Range Delta m1 s1 (p1 + 2) 14 0 len

private def checkSmallDeltaList (Delta e23 : ℕ) (ps : List ℕ) : Bool :=
  let m0 := 525 * 23 ^ e23 * 163
  let s0 := 992 * sigmaPE 23 e23 * 164
  ps.all fun p1 => exps3.all fun a1 => checkP1A1 Delta m0 s0 p1 a1

private def primesP1_lo : List ℕ :=
  [167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

private def primesP1_hi : List ℕ :=
  [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479]

private def primesP1 : List ℕ := primesP1_lo ++ primesP1_hi

private def smallDivsP1 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private lemma primesP1_sieve :
    (List.range 317).all (fun k =>
      let p := 167 + k
      smallDivsP1.any (fun d => decide (p % d = 0)) || primesP1.contains p) = true := by
  decide +kernel

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (hlo : 167 ≤ p) (hhi : p < 484) :
    p ∈ primesP1 := by
  have hk : p - 167 ∈ List.range 317 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primesP1_sieve (p - 167) hk
  have hp_eq : 167 + (p - 167) = p := by omega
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
  if p2 ≤ p1 || 69151 < p1 * p2 then true
  else
    let dpre := 12075 * 163 * p1 * p2
    let spre := 23808 * 164 * (p1 + 1) * (p2 + 1)
    decide (2 * dpre ≤ spre) || decide (spre * 600000 ≤ 2 * dpre * 599999)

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
    {Delta e23 e163 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hDelta : Delta = 2 ∨ Delta = 14)
    (he23_lo : 1 ≤ e23) (he23_le6 : e23 ≤ 6)
    (he163_lo : 1 ≤ e163) (he163_le4 : e163 ≤ 4)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_167 : 167 ≤ p1) (hp2_173 : 173 ≤ p2) (hp3_179 : 179 ≤ p3)
    (hp1_lt : p1 < 484)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2)
    (hn_def : n = 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hD_eq : (∑ d ∈ n.divisors, d) - 2 * n = Delta)
    (hsig_n : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 e23 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) : False := by
  set s0 := 992 * sigmaPE 23 e23 * sigmaPE 163 e163
  set s1 := s0 * sigmaPE p1 a1
  set s2 := s1 * sigmaPE p2 a2
  set s3 := s2 * sigmaPE p3 a3
  have hsig_eq : ∑ d ∈ n.divisors, d = s3 := hsig_n
  have heq_sig : s3 = 2 * (525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Delta := by
    rw [← hn_def, ← hsig_eq]; omega
  have hndvd3_s3 : s3 % 3 ≠ 0 := by
    have hn3 : 3 ∣ 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 525) _) _) _) _) _
    rcases hn3 with ⟨k, hk⟩
    have h1 : s3 = 2 * (3 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd5_s3 : s3 % 5 ≠ 0 := by
    have hn5 : 5 ∣ 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 5 ∣ 525) _) _) _) _) _
    rcases hn5 with ⟨k, hk⟩
    have h1 : s3 = 2 * (5 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd23_s3 : s3 % 23 ≠ 0 := by
    have h23d : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (by omega)
    have hn23 : 23 ∣ 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h23d 525) _) _) _) _
    rcases hn23 with ⟨k, hk⟩
    have h1 : s3 = 2 * (23 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd163_s3 : s3 % 163 ≠ 0 := by
    have h163d : 163 ∣ 163 ^ e163 := dvd_pow_self 163 (by omega)
    have hn163 : 163 ∣ 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h163d _) _) _) _
    rcases hn163 with ⟨k, hk⟩
    have h1 : s3 = 2 * (163 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd7_s3 : Delta = 2 → s3 % 7 ≠ 0 := by
    intro hD2
    have hn7 : 7 ∣ 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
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
        decide_eq_false (hnd 23 hndvd23_s3), decide_eq_false (hnd 163 hndvd163_s3)]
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
  have hsig163_dvd : sigmaPE 163 e163 ∣ s3 :=
    dvd_trans (dvd_mul_left _ _) hs0_dvd
  have hbad23 : badMod Delta (sigmaPE 23 e23) = false := hbad_of_dvd _ hsig23_dvd
  have hbad163 : badMod Delta (sigmaPE 163 e163) = false := hbad_of_dvd _ hsig163_dvd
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
  have he163_14 : e163 = 1 ∨ e163 = 4 := by
    rcases hDelta with rfl | rfl
    · interval_cases e163
      · left; rfl
      · exfalso; exact absurd hbad163 (by decide)
      · exfalso; exact absurd hbad163 (by decide)
      · right; rfl
    · interval_cases e163
      · left; rfl
      · exfalso; exact absurd hbad163 (by decide)
      · exfalso; exact absurd hbad163 (by decide)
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
  -- Rule out e163 = 4 immediately via 525 * 23^2 * 163^4 * 167 * 173 * 179 >= 10^21
  have hQ2_le : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) he23_ge2
  have he163_eq1 : e163 = 1 := by
    rcases he163_14 with h1 | h4
    · exact h1
    · exfalso
      subst h4
      have hle : 525 * 23 ^ 2 * 163 ^ 4 * 167 * 173 * 179 ≤ n := by
        rw [hn_def]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 525 hQ2_le))
          (le_trans hp1_167 hp1_le_pow)) (le_trans hp2_173 hp2_le_pow)) (le_trans hp3_179 hp3_le_pow)
      have hbig : LIMIT ≤ 525 * 23 ^ 2 * 163 ^ 4 * 167 * 173 * 179 := by norm_num [LIMIT]
      omega
  have h163_le : 163 ≤ 163 ^ e163 := by rw [he163_eq1, pow_one]
  have ha1_le3 : a1 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a1 := by omega
    have hpow : 167 ^ 4 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_167 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 525 * 23 ^ 2 * 163 * 167 ^ 4 * 173 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h163_le) hpow)
        (le_trans hp2_173 hp2_le_pow)) (le_trans hp3_179 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 163 * 167 ^ 4 * 173 * 179 := by norm_num [LIMIT]
    omega
  have ha2_le3 : a2 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a2 := by omega
    have hpow : 173 ^ 4 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp2_173 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 525 * 23 ^ 2 * 163 * 167 * 173 ^ 4 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h163_le)
        (le_trans hp1_167 hp1_le_pow)) hpow) (le_trans hp3_179 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 163 * 167 * 173 ^ 4 * 179 := by norm_num [LIMIT]
    omega
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a3 := by omega
    have hpow : 179 ^ 4 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left hp3_179 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 525 * 23 ^ 2 * 163 * 167 * 173 * 179 ^ 4 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h163_le)
        (le_trans hp1_167 hp1_le_pow)) (le_trans hp2_173 hp2_le_pow)) hpow
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 163 * 167 * 173 * 179 ^ 4 := by norm_num [LIMIT]
    omega
  have ha1_mem : a1 ∈ exps3 := by
    have : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have ha2_mem : a2 ∈ exps3 := by
    have : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hckE : checkSmallDeltaList Delta e23 primesP1 = true := by
    rcases he23_valid with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · exact delta2_e4_ok
    · exact delta2_e6_ok
    · exact delta14_e2_ok
    · exact delta14_e4_ok
    · exact delta14_e6_ok
  set m0 := 525 * 23 ^ e23 * 163
  set m1 := m0 * p1 ^ a1
  set m2 := m1 * p2 ^ a2
  have hn_eq : n = m2 * p3 ^ a3 := by
    rw [hn_def, he163_eq1, pow_one]
  have hs0_eq : s0 = 992 * sigmaPE 23 e23 * 164 := by
    dsimp only [s0]; rw [he163_eq1]; rfl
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
    have hl1 : m1 = ([(3, 1), (5, 2), (7, 1), (23, e23), (163, 1), (p1, a1)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m1, m0]; simp; ring
    have hl1_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, e23), (163, 1), (p1, a1)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · dsimp only; decide
      · norm_num
      · exact hp1_p
    have hl1_pw : ([(3, 1), (5, 2), (7, 1), (23, e23), (163, 1), (p1, a1)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig1 : ∑ d ∈ m1.divisors, d = s1 := by
      rw [hl1, sum_divisors_list_prod _ hl1_pr hl1_pw]
      dsimp only [s1]; rw [hs0_eq]
      have h3 : sigmaPE 3 1 = 4 := by decide
      have h5 : sigmaPE 5 2 = 31 := by decide
      have h7 : sigmaPE 7 1 = 8 := by decide
      have h163 : sigmaPE 163 1 = 164 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3, h5, h7, h163]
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
    have hl2 : m2 = ([(3, 1), (5, 2), (7, 1), (23, e23), (163, 1), (p1, a1), (p2, a2)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m2, m1, m0]; simp; ring
    have hl2_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, e23), (163, 1), (p1, a1), (p2, a2)] : List (ℕ × ℕ)), x.1.Prime := by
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
    have hl2_pw : ([(3, 1), (5, 2), (7, 1), (23, e23), (163, 1), (p1, a1), (p2, a2)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig2 : ∑ d ∈ m2.divisors, d = s2 := by
      rw [hl2, sum_divisors_list_prod _ hl2_pr hl2_pw]
      dsimp only [s2, s1]; rw [hs0_eq]
      have h3 : sigmaPE 3 1 = 4 := by decide
      have h5 : sigmaPE 5 2 = 31 := by decide
      have h7 : sigmaPE 7 1 = 8 := by decide
      have h163 : sigmaPE 163 1 = 164 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3, h5, h7, h163]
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
      have := sigmaPE_pos 23 e23; have := sigmaPE_pos 163 e163; have := sigmaPE_pos p1 a1; positivity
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
      have := sigmaPE_pos 23 e23; have := sigmaPE_pos 163 e163; have := sigmaPE_pos p1 a1; positivity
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
      have := sigmaPE_pos 23 e23; have := sigmaPE_pos 163 e163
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
    have h163 : 163 ≤ 164 := by decide
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h525 h23) h163) hp1_s
  have hp2_le_hi : p2 ≤ (348 * s1) / (173 * D1) := by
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
    have hlin : (173 * D1 * p2) * p2 < (348 * s1) * p2 := by
      have h1 : 173 * (D1 * (p2 * p2)) < 173 * (2 * s1 * p2 + 2 * m1) :=
        Nat.mul_lt_mul_of_pos_left hquad (by decide)
      have h2 : 173 * (2 * s1 * p2 + 2 * m1) ≤ 348 * s1 * p2 := by
        have hm1_2 : 2 * 173 * m1 ≤ 2 * s1 * p2 := by
          calc 2 * 173 * m1 ≤ 2 * 173 * s1 := Nat.mul_le_mul_left _ hm1_le_s1
            _ = 2 * s1 * 173 := by ring
            _ ≤ 2 * s1 * p2 := Nat.mul_le_mul_left _ hp2_173
        linarith
      calc (173 * D1 * p2) * p2 = 173 * (D1 * (p2 * p2)) := by ring
        _ < 173 * (2 * s1 * p2 + 2 * m1) := h1
        _ ≤ 348 * s1 * p2 := h2
    have hlt : 173 * D1 * p2 < 348 * s1 := Nat.lt_of_mul_lt_mul_right hlin
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (le_of_lt (by linarith [hlt]))
  have hp1_mem : p1 ∈ primesP1 := mem_primesP1 hp1_p hp1_167 hp1_lt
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
  set p2_hi := (348 * s1) / (173 * D1)
  have hp2_hi_ge : ¬ p2_hi < p1 + 2 := by clear * - hp12 hp2_le_hi; omega
  rw [if_neg hp2_hi_ge] at hck1
  rcases hp1_odd with ⟨u1, hu1⟩
  rcases hp2_odd with ⟨u2, hu2⟩
  set k := (p2 - (p1 + 2)) / 2
  have hp2_eq_k : p1 + 2 + 2 * k = p2 := by dsimp only [k]; omega
  have hk_lt : k < 0 + ((p2_hi - (p1 + 2)) / 2 + 1) := by dsimp only [k]; omega
  have hck_p2 : checkP2At Delta m1 s1 p2 = true := by
    have h := checkP2Range_sound 14 0 ((p2_hi - (p1 + 2)) / 2 + 1) k hck1 (Nat.zero_le k) hk_lt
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
    {e23 e163 a1 a2 a3 p1 p2 p3 n Delta : ℕ}
    (he23_ge2 : 2 ≤ e23) (he163_lo : 1 ≤ e163)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_167 : 167 ≤ p1) (hp2_173 : 173 ≤ p2) (hp3_179 : 179 ≤ p3)
    (hp1_lt : p1 < 484)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_def : n = 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDelta_ge : 18 ≤ Delta)
    (hDelta_ratio : 44 * Delta < n) :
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
  have h163_le : 163 ≤ 163 ^ e163 := by
    calc 163 = 163 ^ 1 := (pow_one 163).symm
      _ ≤ 163 ^ e163 := Nat.pow_le_pow_right (by omega) he163_lo
  have hp2_lt : p2 < 363698 := by
    by_contra hge
    have hle : 525 * 23 ^ 2 * 163 * 167 * 363698 * 363698 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h23_sq) h163_le)
        (le_trans hp1_167 hp1_le_pow)) (le_trans (by omega) hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 163 * 167 * 363698 * 363698 := by norm_num [LIMIT]
    omega
  have hp3_lt : p3 < 764600973 := by
    by_contra hge
    have hle : 525 * 23 ^ 2 * 163 * 167 * 173 * 764600973 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h23_sq) h163_le)
        (le_trans hp1_167 hp1_le_pow)) (le_trans hp2_173 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 163 * 167 * 173 * 764600973 := by norm_num [LIMIT]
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
  have hndvd_A1_163 : ∀ d ∈ A1, ¬ 163 ∣ d := by
    intro d hd h163
    rcases hA1_mem d hd with ⟨x, hx, j, _, rfl⟩
    rcases (by norm_num : Nat.Prime 163).dvd_mul.mp h163 with hx163 | hj163
    · exact absurd (dvd_trans hx163 (hA0_div x hx).1) (by decide)
    · exact absurd ((by norm_num : Nat.Prime 163).dvd_of_dvd_pow hj163) (by decide)
  obtain ⟨A2, hA2_mem, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (A := A1) (L := 18) (p := 163) (by decide) (by decide)
      hndvd_A1_163 (by omega) (by rw [hA1_sum]; exact hA1_cov) e163
  have hsig163_ge : 164 ≤ sigmaPE 163 e163 := sigmaPE_ge_add_one he163_lo
  have hSA2_ge : 42353164 ≤ ∑ d ∈ A2, d := by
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
  have hsig1_ge : 168 ≤ sigmaPE p1 a1 := le_trans (by omega) (sigmaPE_ge_add_one ha1_pos)
  have hSA3_ge : 7115331552 ≤ ∑ d ∈ A3, d := by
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
  have hsig2_ge : 174 ≤ sigmaPE p2 a2 := le_trans (by omega) (sigmaPE_ge_add_one ha2_pos)
  have hSA4_ge : 1238067690048 ≤ ∑ d ∈ A4, d := by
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
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow 23 hj)) (Nat.pow_dvd_pow 163 hk))
        (Nat.pow_dvd_pow p1 hm)) (Nat.pow_dvd_pow p2 hr)) (Nat.pow_dvd_pow p3 ht)
    · have hpos : 0 < 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        have : 0 < 23 ^ e23 := by positivity
        have : 0 < 163 ^ e163 := by positivity
        have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
        have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
        have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
        positivity
      have hpow_le : 23 ^ j * 163 ^ k * p1 ^ m * p2 ^ r * p3 ^ t ≤
          23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) hj) (Nat.pow_le_pow_right (by omega) hk))
          (Nat.pow_le_pow_right (by omega) hm)) (Nat.pow_le_pow_right (by omega) hr))
          (Nat.pow_le_pow_right (by omega) ht)
      calc x * 23 ^ j * 163 ^ k * p1 ^ m * p2 ^ r * p3 ^ t
          = x * (23 ^ j * 163 ^ k * p1 ^ m * p2 ^ r * p3 ^ t) := by ring
        _ ≤ x * (23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left x hpow_le
        _ < 525 * (23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_right hx_lt hpos
        _ = 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
  have hS5_ge : n ≤ 2 * (∑ d ∈ A5, d) := by
    have hsum_eq : ∑ d ∈ A5, d =
        467 * sigmaPE 23 e23 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hA5_sum, hA4_sum, hA3_sum, hA2_sum, hA1_sum]
    rw [hn_def, hsum_eq]
    have h525 : 525 ≤ 2 * 467 := by decide
    have h23 : 23 ^ e23 ≤ sigmaPE 23 e23 := sigmaPE_ge_pow 23 e23
    have h163 : 163 ^ e163 ≤ sigmaPE 163 e163 := sigmaPE_ge_pow 163 e163
    have h1 : p1 ^ a1 ≤ sigmaPE p1 a1 := sigmaPE_ge_pow p1 a1
    have h2 : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
    have h3 : p3 ^ a3 ≤ sigmaPE p3 a3 := sigmaPE_ge_pow p3 a3
    calc 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
        ≤ (2 * 467) * sigmaPE 23 e23 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h525 h23) h163) h1) h2) h3
      _ = 2 * (467 * sigmaPE 23 e23 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
  have hDelta_le : Delta ≤ (∑ d ∈ A5, d) - 18 := by
    have hSA5_big : 1238067690048 ≤ ∑ d ∈ A5, d := by
      rw [hA5_sum]; exact le_trans hSA4_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
    omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Delta hDelta_ge (by rw [← hA5_sum]; exact hDelta_le)
  exact ⟨T, Finset.Subset.trans hT_sub hA5_sub, hT_sum⟩

private lemma big_delta_cov_eQ_eq1
    {e163 a1 a2 a3 p1 p2 p3 n Delta : ℕ}
    (he163_lo : 1 ≤ e163)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_167 : 167 ≤ p1) (hp2_173 : 173 ≤ p2) (hp3_179 : 179 ≤ p3)
    (hp1_lt : p1 < 484)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_def : n = 12075 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hAb_raw : 2 * (12075 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      23808 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDelta_ge : 18 ≤ Delta)
    (hDelta_ratio : 44 * Delta < n) :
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
  have h163_le : 163 ≤ 163 ^ e163 := by
    calc 163 = 163 ^ 1 := (pow_one 163).symm
      _ ≤ 163 ^ e163 := Nat.pow_le_pow_right (by omega) he163_lo
  have hp2_lt : p2 < 1744233 := by
    by_contra hge
    have hle : 12075 * 163 * 167 * 1744233 * 1744233 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 12075 h163_le) (le_trans hp1_167 hp1_le_pow))
        (le_trans (by omega) hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    have hbig : LIMIT ≤ 12075 * 163 * 167 * 1744233 * 1744233 := by norm_num [LIMIT]
    omega
  set C0 := properDivs12075.toFinset
  obtain ⟨hC0_div, hC0_sum, hC0_cov⟩ := seed12075_cov
  have hndvd_C0_163 : ∀ d ∈ C0, ¬ 163 ∣ d := by
    intro d hd h163
    exact absurd (dvd_trans h163 (hC0_div d hd).1) (by decide)
  obtain ⟨C1, hC1_mem, hC1_sum, hC1_cov⟩ :=
    cover_mul_prime_pow_sym (A := C0) (L := 18) (p := 163) (by decide) (by decide)
      hndvd_C0_163 (by rw [hC0_sum]; norm_num)
      (by rw [hC0_sum]; exact hC0_cov) e163
  rw [hC0_sum] at hC1_sum hC1_cov
  have hsig163_ge : 164 ≤ sigmaPE 163 e163 := sigmaPE_ge_add_one he163_lo
  have hSC1_ge : 1924212 ≤ ∑ d ∈ C1, d := by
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
  have hsig1_ge : 168 ≤ sigmaPE p1 a1 := le_trans (by omega) (sigmaPE_ge_add_one ha1_pos)
  have hSC2_ge : 323267616 ≤ ∑ d ∈ C2, d := by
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
  have hsig2_ge : 174 ≤ sigmaPE p2 a2 := le_trans (by omega) (sigmaPE_ge_add_one ha2_pos)
  have hSC3_ge : 56248565184 ≤ ∑ d ∈ C3, d := by
    rw [hC3_sum]; nlinarith
  set P := 163 ^ e163 * p1 ^ a1 * p2 ^ a2
  have hSC3_ge_P : 11733 * P ≤ ∑ d ∈ C3, d := by
    rw [hC3_sum, hC2_sum, hC1_sum]
    dsimp only [P]
    have h163 := sigmaPE_ge_pow 163 e163
    have h1 := sigmaPE_ge_pow p1 a1
    have h2 := sigmaPE_ge_pow p2 a2
    calc 11733 * (163 ^ e163 * p1 ^ a1 * p2 ^ a2)
        = 11733 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 := by ring
      _ ≤ 11733 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 11733 h163) h1) h2
  have hstep_p3 : 2 * 18 + p3 * 18 ≤ (∑ d ∈ C3, d) + 1 := by
    by_cases hP_ge : 11271667 ≤ P
    · have hprod_lt : 12075 * P * p3 < LIMIT := by
        have hle : 12075 * P * p3 ≤ n := by
          rw [hn_def]; dsimp only [P]
          have : 12075 * (163 ^ e163 * p1 ^ a1 * p2 ^ a2) * p3 =
              12075 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 := by ring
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
      have he163_eq : e163 = 1 := by
        by_contra hne
        have hge : 2 ≤ e163 := by omega
        have h1 : 163 ^ 2 * 167 * 173 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hge)
            (le_trans hp1_167 hp1_le_pow)) (le_trans hp2_173 hp2_le_pow)
        have h2 : 11271667 ≤ 163 ^ 2 * 167 * 173 := by norm_num
        omega
      have ha1_eq : a1 = 1 := by
        by_contra hne
        have hge : 2 ≤ a1 := by omega
        have hpow : 167 ^ 2 ≤ p1 ^ a1 :=
          le_trans (Nat.pow_le_pow_left hp1_167 2) (Nat.pow_le_pow_right (by omega) hge)
        have h1 : 163 * 167 ^ 2 * 173 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul h163_le hpow) (le_trans hp2_173 hp2_le_pow)
        have h2 : 11271667 ≤ 163 * 167 ^ 2 * 173 := by norm_num
        omega
      have ha2_eq : a2 = 1 := by
        by_contra hne
        have hge : 2 ≤ a2 := by omega
        have hpow : 173 ^ 2 ≤ p2 ^ a2 :=
          le_trans (Nat.pow_le_pow_left hp2_173 2) (Nat.pow_le_pow_right (by omega) hge)
        have h1 : 163 * 167 * 173 ^ 2 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul h163_le (le_trans hp1_167 hp1_le_pow)) hpow
        have h2 : 11271667 ≤ 163 * 167 * 173 ^ 2 := by norm_num
        omega
      have hP_eq : P = 163 * p1 * p2 := by
        dsimp only [P]; rw [he163_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]
      have hp1p2_le : p1 * p2 ≤ 69151 := by
        have h1 : 163 * (p1 * p2) < 11271667 := by
          calc 163 * (p1 * p2) = 163 * p1 * p2 := by ring
            _ = P := hP_eq.symm
            _ < 11271667 := hP_lt'
        omega
      have hp2_lt484 : p2 < 484 := by
        by_contra hge
        have h1 : 167 * 484 ≤ p1 * p2 := Nat.mul_le_mul hp1_167 (by omega)
        omega
      have hckP := List.all_eq_true.mp (List.all_eq_true.mp smallP_ok p1
        (mem_primesP1 hp1_p hp1_167 hp1_lt)) p2 (mem_primesP1 hp2_p (by omega) hp2_lt484)
      dsimp only [checkSmallPPair] at hckP
      have hcondP : (p2 ≤ p1 || 69151 < p1 * p2) = false := by
        rw [decide_eq_false (by clear * - hp12; omega), decide_eq_false (by clear * - hp1p2_le; omega)]; rfl
      rw [if_neg (by rw [hcondP]; decide)] at hckP
      set dpre := 12075 * 163 * p1 * p2
      set spre := 23808 * 164 * (p1 + 1) * (p2 + 1)
      rcases Bool.or_eq_true_iff.mp hckP with hab_pre | hcap_p3
      · exfalso
        have h1 := of_decide_eq_true hab_pre
        have hd_pos : 0 < dpre := by dsimp only [dpre]; positivity
        have hd_dvd : dpre ∣ n := ⟨p3 ^ a3, by
          rw [hn_def, he163_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]⟩
        have hd_lt : dpre < n := by
          have hgt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) hp3_le_pow
          calc dpre = dpre * 1 := (mul_one dpre).symm
            _ < dpre * p3 ^ a3 := Nat.mul_lt_mul_of_pos_left hgt1 hd_pos
            _ = n := by rw [hn_def, he163_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]
        have hdef_pre : ∑ d ∈ dpre.divisors, d < 2 * dpre :=
          sum_divisors_lt_of_deficient hd_pos (hDef dpre (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hl_pre : dpre = ([(3, 1), (5, 2), (7, 1), (23, 1), (163, 1), (p1, 1), (p2, 1)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
          dsimp only [dpre]; simp; ring
        have hl_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, 1), (163, 1), (p1, 1), (p2, 1)] : List (ℕ × ℕ)), x.1.Prime := by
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
        have hl_pw : ([(3, 1), (5, 2), (7, 1), (23, 1), (163, 1), (p1, 1), (p2, 1)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
          simp [List.pairwise_cons]; omega
        have hsig_pre : ∑ d ∈ dpre.divisors, d = spre := by
          rw [hl_pre, sum_divisors_list_prod _ hl_pr hl_pw]
          dsimp only [spre]
          have h3 : sigmaPE 3 1 = 4 := by decide
          have h5 : sigmaPE 5 2 = 31 := by decide
          have h7 : sigmaPE 7 1 = 8 := by decide
          have h23 : sigmaPE 23 1 = 24 := by decide
          have h163 : sigmaPE 163 1 = 164 := by decide
          have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
          have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            h3, h5, h7, h23, h163, hs1, hs2]
          ring
        rw [hsig_pre] at hdef_pre
        omega
      · have h1 := of_decide_eq_true hcap_p3
        have hp3_lt_600k : p3 < 600000 := by
          by_contra hge
          have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 600000) (by norm_num) (by clear * - hge; omega) a3
          have hsub : (600000 : ℕ) - 1 = 599999 := by norm_num
          rw [hsub] at h3
          have hsig1 : ∀ q : ℕ, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
          have hAb' : 2 * (dpre * p3 ^ a3) < spre * sigmaPE p3 a3 := by
            rw [he163_eq, ha1_eq, ha2_eq, hsig1, hsig1, hsig1, pow_one, pow_one, pow_one] at hAb_raw
            exact hAb_raw
          have hmul : (2 * (dpre * p3 ^ a3)) * 599999 < (2 * (dpre * p3 ^ a3)) * 599999 := by
            calc (2 * (dpre * p3 ^ a3)) * 599999
                < (spre * sigmaPE p3 a3) * 599999 := Nat.mul_lt_mul_of_pos_right hAb' (by norm_num)
              _ = spre * (sigmaPE p3 a3 * 599999) := by ring
              _ < spre * (p3 ^ a3 * 600000) := Nat.mul_lt_mul_of_pos_left h3 (by dsimp only [spre]; positivity)
              _ = (spre * 600000) * p3 ^ a3 := by ring
              _ ≤ (2 * dpre * 599999) * p3 ^ a3 := Nat.mul_le_mul_right _ h1
              _ = (2 * (dpre * p3 ^ a3)) * 599999 := by ring
          exact lt_irrefl _ hmul
        clear * - hp3_lt_600k hSC3_ge; omega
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
        (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow 163 hk))
        (Nat.pow_dvd_pow p1 hm)) (Nat.pow_dvd_pow p2 hr)) (Nat.pow_dvd_pow p3 ht)
    · have hpos : 0 < 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        have : 0 < 163 ^ e163 := by positivity
        have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
        have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
        have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
        positivity
      have hpow_le : 163 ^ k * p1 ^ m * p2 ^ r * p3 ^ t ≤
          163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_le_pow_right (by omega) hm))
          (Nat.pow_le_pow_right (by omega) hr)) (Nat.pow_le_pow_right (by omega) ht)
      calc x * 163 ^ k * p1 ^ m * p2 ^ r * p3 ^ t
          = x * (163 ^ k * p1 ^ m * p2 ^ r * p3 ^ t) := by ring
        _ ≤ x * (163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left x hpow_le
        _ < 12075 * (163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_right hx_lt hpos
        _ = 12075 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
  have hS4_ge : n ≤ 2 * (∑ d ∈ C4, d) := by
    have hsum_eq : ∑ d ∈ C4, d =
        11733 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hC4_sum, hC3_sum, hC2_sum, hC1_sum]
    rw [hn_def, hsum_eq]
    have h12075 : 12075 ≤ 2 * 11733 := by norm_num
    have h163 : 163 ^ e163 ≤ sigmaPE 163 e163 := sigmaPE_ge_pow 163 e163
    have h1 : p1 ^ a1 ≤ sigmaPE p1 a1 := sigmaPE_ge_pow p1 a1
    have h2 : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
    have h3 : p3 ^ a3 ≤ sigmaPE p3 a3 := sigmaPE_ge_pow p3 a3
    calc 12075 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
        ≤ (2 * 11733) * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h12075 h163) h1) h2) h3
      _ = 2 * (11733 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
  have hDelta_le : Delta ≤ (∑ d ∈ C4, d) - 18 := by
    have hSC4_big : 56248565184 ≤ ∑ d ∈ C4, d := by
      rw [hC4_sum]; exact le_trans hSC3_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
    omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hC4_cov Delta hDelta_ge (by rw [← hC4_sum]; exact hDelta_le)
  exact ⟨T, Finset.Subset.trans hT_sub hC4_sub, hT_sum⟩

/- ### Part 7: Main box-closure theorem -/

private theorem main_proof :
    H3Box1 := by
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ ⟨hpr_all, hpw_all⟩ n hn_lt hWeird hDef
  -- Unpack fixed prefix xs = [(3,1), (5,2), (7,1), (23,e23), (163,e163)]
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨q3, e3⟩, xs1, h3, hslots1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots1 with ⟨⟨q5, e5⟩, xs2, h5, hslots2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots2 with ⟨⟨q7, e7⟩, xs3, h7, hslots3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots3 with ⟨⟨q23, e23⟩, xs4, h23, hslots4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots4 with ⟨⟨q163, e163⟩, xs5, h163, hslots5, rfl⟩
  have hxs5 : xs5 = [] := List.forall₂_nil_left_iff.mp hslots5
  subst hxs5
  rcases h3 with ⟨_, hq3, _, he3⟩
  rcases h5 with ⟨_, hq5, _, he5⟩
  rcases h7 with ⟨_, hq7, _, he7⟩
  rcases h23 with ⟨_, hq23, he23_lo, _⟩
  rcases h163 with ⟨_, hq163, he163_lo, _⟩
  dsimp only at hq3 he3 hq5 he5 hq7 he7 hq23 he23_lo hq163 he163_lo
  have hq3' : q3 = 3 := hq3.symm; subst hq3'
  have he3' : e3 = 1 := (he3 rfl).symm; subst he3'
  have hq5' : q5 = 5 := hq5.symm; subst hq5'
  have he5' : e5 = 2 := (he5 rfl).symm; subst he5'
  have hq7' : q7 = 7 := hq7.symm; subst hq7'
  have he7' : e7 = 1 := (he7 rfl).symm; subst he7'
  have hq23' : q23 = 23 := hq23.symm; subst hq23'
  have hq163' : q163 = 163 := hq163.symm; subst hq163'
  -- Unpack 3-prime tail ys = [(p1,a1), (p2,a2), (p3,a3)]
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_ge165, _, hp1_p, hp1_odd, ha1_pos,
    hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  -- Exact first admissible tail (167, 173, 179)
  have hp1_167 : 167 ≤ p1 := by
    by_contra hlt
    have : p1 = 165 ∨ p1 = 166 := by omega
    rcases this with rfl | rfl <;> exact absurd hp1_p (by norm_num)
  have hp2_173 : 173 ≤ p2 := by
    by_contra hlt
    have : 169 ≤ p2 := by omega
    have : p2 < 173 := by omega
    interval_cases p2 <;> exact absurd hp2_p (by norm_num)
  have hp3_179 : 179 ≤ p3 := by
    by_contra hlt
    have : 175 ≤ p3 := by omega
    have : p3 < 179 := by omega
    interval_cases p3 <;> exact absurd hp3_p (by norm_num)
  -- Express n and sigma(n) cleanly
  have hn_list : n = (([(3, 1), (5, 2), (7, 1), (23, e23), (163, e163)] ++
      [(p1, a1), (p2, a2), (p3, a3)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_def : n = 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_list]; simp; ring
  have hsig_n : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 e23 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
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
      have : 0 < 163 ^ e163 := by positivity
      have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
      have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
      have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
      positivity
    exact sum_divisors_gt_of_abundant hn_pos hWeird.1
  have hsig_gt : 2 * (525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      992 * sigmaPE 23 e23 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_def, ← hsig_n]; exact hAb_div
  -- Strict ordered cap p1 < 484 and global ratio 44 * Delta < n
  have hQ_ub : sigmaPE 23 e23 * 22 < 23 ^ e23 * 23 :=
    sigmaPE_mul_sub_lt_of_le (p := 23) (b := 23) (by decide) le_rfl e23
  have h163_ub : sigmaPE 163 e163 * 162 < 163 ^ e163 * 163 :=
    sigmaPE_mul_sub_lt_of_le (p := 163) (b := 163) (by decide) le_rfl e163
  have hp1_lt : p1 < 484 := by
    by_contra hge
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 484) (by decide) (by omega) a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 486) (by decide) (by omega) a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 488) (by decide) (by omega) a3
    have hprod : (sigmaPE 23 e23 * 22) * (sigmaPE 163 e163 * 162) *
        (sigmaPE p1 a1 * 483) * (sigmaPE p2 a2 * 485) * (sigmaPE p3 a3 * 487) <
        (23 ^ e23 * 23) * (163 ^ e163 * 163) *
        (p1 ^ a1 * 484) * (p2 ^ a2 * 486) * (p3 ^ a3 * 488) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt hQ_ub h163_ub) h1) h2) h3
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 992)
    have h2' := Nat.mul_lt_mul_of_pos_right hsig_gt (by norm_num : 0 < 22 * 162 * 483 * 485 * 487)
    have hconst : 992 * 23 * 163 * 484 * 486 * 488 ≤ 2 * 525 * (22 * 162 * 483 * 485 * 487) := by norm_num
    have h3' : 2 * (525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (22 * 162 * 483 * 485 * 487) <
        2 * (525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (22 * 162 * 483 * 485 * 487) := by
      calc _ < (992 * sigmaPE 23 e23 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
              (22 * 162 * 483 * 485 * 487) := h2'
        _ = 992 * ((sigmaPE 23 e23 * 22) * (sigmaPE 163 e163 * 162) *
              (sigmaPE p1 a1 * 483) * (sigmaPE p2 a2 * 485) * (sigmaPE p3 a3 * 487)) := by ring
        _ < 992 * ((23 ^ e23 * 23) * (163 ^ e163 * 163) *
              (p1 ^ a1 * 484) * (p2 ^ a2 * 486) * (p3 ^ a3 * 488)) := h1'
        _ = (992 * 23 * 163 * 484 * 486 * 488) *
              (23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (2 * 525 * (22 * 162 * 483 * 485 * 487)) *
              (23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ hconst
        _ = 2 * (525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
              (22 * 162 * 483 * 485 * 487) := by ring
    exact lt_irrefl _ h3'
  -- Excess Delta = sigma(n) - 2*n and 44 * Delta < n
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_ratio : 44 * Delta < n := by
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 167) (by decide) hp1_167 a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 173) (by decide) hp2_173 a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 179) (by decide) hp3_179 a3
    have hprod : (sigmaPE 23 e23 * 22) * (sigmaPE 163 e163 * 162) *
        (sigmaPE p1 a1 * 166) * (sigmaPE p2 a2 * 172) * (sigmaPE p3 a3 * 178) <
        (23 ^ e23 * 23) * (163 ^ e163 * 163) *
        (p1 ^ a1 * 167) * (p2 ^ a2 * 173) * (p3 ^ a3 * 179) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt hQ_ub h163_ub) h1) h2) h3
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 992 * 44)
    have hconst : 992 * 44 * 23 * 163 * 167 * 173 * 179 ≤ 89 * 525 * (22 * 162 * 166 * 172 * 178) := by norm_num
    have h44 : (44 * (∑ d ∈ n.divisors, d)) * (22 * 162 * 166 * 172 * 178) <
        (89 * n) * (22 * 162 * 166 * 172 * 178) := by
      calc (44 * (∑ d ∈ n.divisors, d)) * (22 * 162 * 166 * 172 * 178)
          = (992 * 44) * ((sigmaPE 23 e23 * 22) * (sigmaPE 163 e163 * 162) *
              (sigmaPE p1 a1 * 166) * (sigmaPE p2 a2 * 172) * (sigmaPE p3 a3 * 178)) := by rw [hsig_n]; ring
        _ < (992 * 44) * ((23 ^ e23 * 23) * (163 ^ e163 * 163) *
              (p1 ^ a1 * 167) * (p2 ^ a2 * 173) * (p3 ^ a3 * 179)) := h1'
        _ = (992 * 44 * 23 * 163 * 167 * 173 * 179) *
              (23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (89 * 525 * (22 * 162 * 166 * 172 * 178)) *
              (23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ hconst
        _ = (89 * n) * (22 * 162 * 166 * 172 * 178) := by rw [hn_def]; ring
    have hlt := Nat.lt_of_mul_lt_mul_right h44
    dsimp only [Delta]; omega
  -- Global exponent bounds e23 <= 6, e163 <= 4
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  have h163_le : 163 ≤ 163 ^ e163 := by
    calc 163 = 163 ^ 1 := (pow_one 163).symm
      _ ≤ 163 ^ e163 := Nat.pow_le_pow_right (by omega) he163_lo
  have h23_le : 23 ≤ 23 ^ e23 := by
    calc 23 = 23 ^ 1 := (pow_one 23).symm
      _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) he23_lo
  have he23_le6 : e23 ≤ 6 := by
    by_contra hgt
    have h7 : 7 ≤ e23 := by omega
    have hle : 525 * 23 ^ 7 * 163 * 167 * 173 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by omega) h7)) h163_le)
        (le_trans hp1_167 hp1_le_pow)) (le_trans hp2_173 hp2_le_pow)) (le_trans hp3_179 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 7 * 163 * 167 * 173 * 179 := by norm_num [LIMIT]
    omega
  have he163_le4 : e163 ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ e163 := by omega
    have hle : 525 * 23 * 163 ^ 5 * 167 * 173 * 179 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h23_le) (Nat.pow_le_pow_right (by omega) h5))
        (le_trans hp1_167 hp1_le_pow)) (le_trans hp2_173 hp2_le_pow)) (le_trans hp3_179 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 * 163 ^ 5 * 167 * 173 * 179 := by norm_num [LIMIT]
    omega
  -- Parity: 32 | 992 | sigma(n) and Odd n => Delta % 4 = 2
  have hn_odd : Odd n := by
    rw [hn_def]
    exact (((((by decide : Odd 525).mul ((by decide : Odd 23).pow)).mul
      ((by decide : Odd 163).pow)).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow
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
        big_delta_cov_eQ_ge2 he23_2 he163_lo ha1_pos ha2_pos ha3_pos
          hp1_p hp2_p hp3_p hp1_167 hp2_173 hp3_179 hp1_lt hp12 hp23
          hn_def hn_lt hD18 hDelta_ratio
      exact weird_contradiction_of_cover hWeird hT_sub hT_sum
    · have he23_1 : e23 = 1 := by omega
      have hn_def1 : n = 12075 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        rw [hn_def, he23_1, pow_one]
      have hAb_raw1 : 2 * (12075 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          23808 * sigmaPE 163 e163 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        have hs23 : sigmaPE 23 1 = 24 := by decide
        have h := hsig_gt
        rw [he23_1, pow_one, hs23] at h
        exact h
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        big_delta_cov_eQ_eq1 he163_lo ha1_pos ha2_pos ha3_pos
          hp1_p hp2_p hp3_p hp1_167 hp2_173 hp3_179 hp1_lt hp12 hp23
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
        have hpos : 0 < 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
          have : 0 < 23 ^ e23 := by positivity
          have : 0 < 163 ^ e163 := by positivity
          have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
          have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
          have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
          positivity
        have hre : 525 * 23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 =
            525 * (23 ^ e23 * 163 ^ e163 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        rw [hre]; exact Nat.le_mul_of_pos_right 525 hpos
      omega
    rcases hD_cases with h2 | h6 | h10 | h14
    · exact small_delta_elim (Or.inl h2) he23_lo he23_le6 he163_lo he163_le4
        ha1_pos ha2_pos ha3_pos hp1_p hp2_p hp1_167 hp2_173 hp3_179 hp1_lt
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
    · exact small_delta_elim (Or.inr h14) he23_lo he23_le6 he163_lo he163_le4
        ha1_pos ha2_pos ha3_pos hp1_p hp2_p hp1_167 hp2_173 hp3_179 hp1_lt
        hp12 hp23 hp1_odd hp2_odd hn_def hn_lt hDef hAb_div rfl hsig_n

end Erdos470Cutoff165P23P163H1

namespace Erdos470Cutoff183P23P181H2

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

/- ### Part 2: Exact pure-`ℕ` binary-split leaf checker for `Δ = 14` and `smallP` check -/

private def badMod14 (s : ℕ) : Bool :=
  decide (s % 3 = 0) || decide (s % 5 = 0) || decide (s % 23 = 0) || decide (s % 181 = 0)

private def exps3 : List ℕ := [1, 2, 3]

private def checkLeaf14 (m2 s2 p2 : ℕ) : Bool :=
  if !(decide (s2 < 2 * m2)) || !(decide (2 * m2 * (p2 + 1) < s2 * (p2 + 2))) then true
  else
    let D := 2 * m2 - s2
    let q := s2 / D + 1
    let ok1 :=
      decide ((s2 - 14) % D ≠ 0) ||
      decide ((s2 - 14) / D ≤ p2) ||
      decide (LIMIT ≤ m2 * ((s2 - 14) / D))
    let ok2 :=
      decide (LIMIT ≤ m2 * q * q) ||
      decide (s2 * (q * q + q + 1) ≠ 2 * m2 * q * q + 14)
    let ok3 :=
      decide (LIMIT ≤ m2 * q * q * q) ||
      decide (s2 * (q * q * q + q * q + q + 1) ≠ 2 * m2 * q * q * q + 14)
    decide (14 < s2) && ok1 && ok2 && ok3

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

private lemma leaf14_no_sol {m2 s2 p2 p3 a3 : ℕ}
    (hck : checkLeaf14 m2 s2 p2 = true)
    (hs2_lt : s2 < 2 * m2)
    (hab2 : 2 * m2 * (p2 + 1) < s2 * (p2 + 2))
    (hp23 : p2 + 2 ≤ p3)
    (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 3)
    (hn_lt : m2 * p3 ^ a3 < LIMIT)
    (heq : s2 * sigmaPE p3 a3 = 2 * (m2 * p3 ^ a3) + 14) : False := by
  unfold checkLeaf14 at hck
  have hcond : (!(decide (s2 < 2 * m2)) || !(decide (2 * m2 * (p2 + 1) < s2 * (p2 + 2)))) = false := by
    rw [decide_eq_true hs2_lt, decide_eq_true hab2]; rfl
  rw [if_neg (by rw [hcond]; decide)] at hck
  set D := 2 * m2 - s2
  have hD_pos : 0 < D := by dsimp only [D]; omega
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hDlt, hok1⟩, hok2⟩, hok3⟩
  have hs2_gt : 14 < s2 := of_decide_eq_true hDlt
  have ha3_cases : a3 = 1 ∨ a3 = 2 ∨ a3 = 3 := by omega
  rcases ha3_cases with rfl | rfl | rfl
  · have hsig1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hmul : D * p3 = s2 - 14 := by
      rw [hsig1, pow_one, mul_add, mul_one] at heq
      have hadd : D * p3 + s2 * p3 = 2 * (m2 * p3) := by
        rw [← add_mul, show D + s2 = 2 * m2 by dsimp only [D]; omega]; ring
      clear * - heq hadd hs2_gt; omega
    have hmod0 : (s2 - 14) % D = 0 := by rw [← hmul, Nat.mul_mod_right]
    have hdiv_eq : (s2 - 14) / D = p3 := by rw [← hmul, Nat.mul_div_cancel_left p3 hD_pos]
    rw [pow_one] at hn_lt
    rcases Bool.or_eq_true_iff.mp hok1 with h12 | hlim
    · rcases Bool.or_eq_true_iff.mp h12 with hmod | hle
      · exact (of_decide_eq_true hmod) hmod0
      · have := of_decide_eq_true hle; rw [hdiv_eq] at this; omega
    · have := of_decide_eq_true hlim; rw [hdiv_eq] at this; omega
  · have hsig2 : sigmaPE p3 2 = p3 * p3 + p3 + 1 := by simp [sigmaPE]; ring
    have hpow2 : p3 ^ 2 = p3 * p3 := by ring
    rw [hsig2, hpow2] at heq
    have hDp3 : D * (p3 * p3) = s2 * p3 + (s2 - 14) := by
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
    have hDp3 : D * (p3 * p3 * p3) = s2 * (p3 * p3) + s2 * p3 + (s2 - 14) := by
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

private def checkP2At (m1 s1 p2 : ℕ) : Bool :=
  if LIMIT ≤ m1 * p2 * (p2 + 2) then true
  else if p2 % 3 = 0 || p2 % 5 = 0 || p2 % 7 = 0 then true
  else
    exps3.all fun a2 =>
      let m2 := m1 * p2 ^ a2
      if LIMIT ≤ m2 * (p2 + 2) then true
      else
        let s2 := s1 * sigmaPE p2 a2
        if badMod14 s2 then true
        else checkLeaf14 m2 s2 p2

private def checkP2Range (m1 s1 base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, len =>
      if len = 0 then true
      else if LIMIT ≤ m1 * (base + 2 * lo) * (base + 2 * lo + 2) then true
      else if len = 1 then checkP2At m1 s1 (base + 2 * lo)
      else
        let half := len / 2
        checkP2Range m1 s1 base fuel lo half &&
        checkP2Range m1 s1 base fuel (lo + half) (len - half)

private lemma checkP2Range_sound {m1 s1 base : ℕ} :
    ∀ fuel lo len k,
      checkP2Range m1 s1 base fuel lo len = true →
      lo ≤ k → k < lo + len →
      m1 * (base + 2 * k) * (base + 2 * k + 2) < LIMIT →
      checkP2At m1 s1 (base + 2 * k) = true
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

private def checkP1A1 (m0 s0 p1 a1 : ℕ) : Bool :=
  let m1 := m0 * p1 ^ a1
  if LIMIT ≤ m1 * (p1 + 2) * (p1 + 4) then true
  else
    let s1 := s0 * sigmaPE p1 a1
    if badMod14 s1 then true
    else if !(decide (s1 < 2 * m1)) || !(decide (2 * m1 * (p1 + 1) * (p1 + 3) < s1 * (p1 + 2) * (p1 + 4))) then true
    else
      let len := (1264 - (p1 + 2)) / 2 + 1
      checkP2Range m1 s1 (p1 + 2) 11 0 len

private def primesP1 : List ℕ :=
  [191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433]

private def smallDivsP1 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private lemma primesP1_sieve :
    (List.range 247).all (fun k =>
      let p := 191 + k
      smallDivsP1.any (fun d => decide (p % d = 0)) || primesP1.contains p) = true := by
  decide +kernel

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (hlo : 191 ≤ p) (hhi : p < 438) :
    p ∈ primesP1 := by
  have hk : p - 191 ∈ List.range 247 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primesP1_sieve (p - 191) hk
  have hp_eq : 191 + (p - 191) = p := by omega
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

private def checkSmallDeltaPair (e23 e181 : ℕ) : Bool :=
  let m0 := 525 * 23 ^ e23 * 181 ^ e181
  let s0 := 992 * sigmaPE 23 e23 * sigmaPE 181 e181
  primesP1.all fun p1 => exps3.all fun a1 => checkP1A1 m0 s0 p1 a1

private lemma delta14_2_1_ok : checkSmallDeltaPair 2 1 = true := by decide +kernel
private lemma delta14_2_3_ok : checkSmallDeltaPair 2 3 = true := by decide +kernel
private lemma delta14_4_1_ok : checkSmallDeltaPair 4 1 = true := by decide +kernel
private lemma delta14_6_1_ok : checkSmallDeltaPair 6 1 = true := by decide +kernel

private def checkSmallPPair (p1 p2 : ℕ) : Bool :=
  if p2 ≤ p1 || 62274 < p1 * p2 then true
  else
    let dpre := 12075 * 181 * p1 * p2
    let spre := 23808 * 182 * (p1 + 1) * (p2 + 1)
    decide (2 * dpre ≤ spre) || decide (spre * 10000000 ≤ 2 * dpre * 9999999)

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

/- ### Part 5: Elimination of `Δ = 2` (immediate modular obstruction) and `Δ = 14` (binary-split leaf check) -/

private lemma delta2_elim
    {e23 e181 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he181_lo : 1 ≤ e181) (he181_le4 : e181 ≤ 4)
    (hn_def : n = 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hD2 : (∑ d ∈ n.divisors, d) - 2 * n = 2)
    (hsig_n : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) : False := by
  set s := ∑ d ∈ n.divisors, d
  have heq : s = 2 * n + 2 := by dsimp only [s]; omega
  have hndvd : ∀ q : ℕ, q ∣ 525 → q > 2 → s % q ≠ 0 := by
    intro q hq525 hq2 h0
    have hqn : q ∣ n := by
      rw [hn_def]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq525 _) _) _) _) _
    rcases hqn with ⟨k, hk⟩
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨m, hm⟩
    have hqm : q * m = q * (2 * k) + 2 := by
      have : q * m = 2 * (q * k) + 2 := by rw [← hm, ← hk]; exact heq
      linarith
    have : 2 % q = 0 := by
      have h1 : 2 = q * (m - 2 * k) := by
        have hle : 2 * k ≤ m := by
          by_contra hgt
          have : m < 2 * k := by omega
          have : q * m < q * (2 * k) := Nat.mul_lt_mul_of_pos_left this (by omega)
          omega
        rw [Nat.mul_sub]; omega
      rw [h1, Nat.mul_mod_right]
    rw [Nat.mod_eq_of_lt hq2] at this; omega
  have hsig181_dvd : sigmaPE 181 e181 ∣ s := by
    rw [hsig_n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have h3 : ¬ 3 ∣ sigmaPE 181 e181 := fun h => hndvd 3 (by decide) (by decide) (Nat.mod_eq_zero_of_dvd (dvd_trans h hsig181_dvd))
  have h5 : ¬ 5 ∣ sigmaPE 181 e181 := fun h => hndvd 5 (by decide) (by decide) (Nat.mod_eq_zero_of_dvd (dvd_trans h hsig181_dvd))
  have h7 : ¬ 7 ∣ sigmaPE 181 e181 := fun h => hndvd 7 (by decide) (by decide) (Nat.mod_eq_zero_of_dvd (dvd_trans h hsig181_dvd))
  interval_cases e181
  · exact h7 (by decide)
  · exact h3 (by decide)
  · exact h7 (by decide)
  · exact h5 (by decide)

private lemma delta14_elim
    {e23 e181 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he23_lo : 1 ≤ e23) (he23_le6 : e23 ≤ 6)
    (he181_lo : 1 ≤ e181) (he181_le4 : e181 ≤ 4)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_191 : 191 ≤ p1) (hp2_193 : 193 ≤ p2) (hp3_197 : 197 ≤ p3)
    (hp1_lt : p1 < 438) (hp2_lt : p2 < 1265)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2)
    (hn_def : n = 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hD14 : (∑ d ∈ n.divisors, d) - 2 * n = 14)
    (hsig_n : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) : False := by
  set s0 := 992 * sigmaPE 23 e23 * sigmaPE 181 e181
  set s1 := s0 * sigmaPE p1 a1
  set s2 := s1 * sigmaPE p2 a2
  set s3 := s2 * sigmaPE p3 a3
  have hsig_eq : ∑ d ∈ n.divisors, d = s3 := hsig_n
  have heq_sig : s3 = 2 * (525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 14 := by
    rw [← hn_def, ← hsig_eq]; omega
  have hndvd3_s3 : s3 % 3 ≠ 0 := by
    have hn3 : 3 ∣ 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 525) _) _) _) _) _
    rcases hn3 with ⟨k, hk⟩
    have h1 : s3 = 2 * (3 * k) + 14 := by rw [← hk]; exact heq_sig
    omega
  have hndvd5_s3 : s3 % 5 ≠ 0 := by
    have hn5 : 5 ∣ 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 5 ∣ 525) _) _) _) _) _
    rcases hn5 with ⟨k, hk⟩
    have h1 : s3 = 2 * (5 * k) + 14 := by rw [← hk]; exact heq_sig
    omega
  have hndvd23_s3 : s3 % 23 ≠ 0 := by
    have h23d : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (by omega)
    have hn23 : 23 ∣ 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h23d 525) _) _) _) _
    rcases hn23 with ⟨k, hk⟩
    have h1 : s3 = 2 * (23 * k) + 14 := by rw [← hk]; exact heq_sig
    omega
  have hndvd181_s3 : s3 % 181 ≠ 0 := by
    have h181d : 181 ∣ 181 ^ e181 := dvd_pow_self 181 (by omega)
    have hn181 : 181 ∣ 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h181d _) _) _) _
    rcases hn181 with ⟨k, hk⟩
    have h1 : s3 = 2 * (181 * k) + 14 := by rw [← hk]; exact heq_sig
    omega
  have hbad_of_dvd : ∀ s : ℕ, s ∣ s3 → badMod14 s = false := by
    intro s hs
    have hnd : ∀ d : ℕ, s3 % d ≠ 0 → s % d ≠ 0 := fun d hd h0 =>
      hd (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hs))
    dsimp only [badMod14]
    rw [decide_eq_false (hnd 3 hndvd3_s3), decide_eq_false (hnd 5 hndvd5_s3),
        decide_eq_false (hnd 23 hndvd23_s3), decide_eq_false (hnd 181 hndvd181_s3)]
    rfl
  have hs2_dvd : s2 ∣ s3 := dvd_mul_right s2 _
  have hs1_dvd : s1 ∣ s3 := dvd_trans (dvd_mul_right s1 _) hs2_dvd
  have hs0_dvd : s0 ∣ s3 := dvd_trans (dvd_mul_right s0 _) hs1_dvd
  have hbad1 : badMod14 s1 = false := hbad_of_dvd s1 hs1_dvd
  have hbad2 : badMod14 s2 = false := hbad_of_dvd s2 hs2_dvd
  have hsig23_dvd : sigmaPE 23 e23 ∣ s3 :=
    dvd_trans (dvd_trans (dvd_mul_left _ 992) (dvd_mul_right _ _)) hs0_dvd
  have hsig181_dvd : sigmaPE 181 e181 ∣ s3 :=
    dvd_trans (dvd_mul_left _ _) hs0_dvd
  have hbad23 : badMod14 (sigmaPE 23 e23) = false := hbad_of_dvd _ hsig23_dvd
  have hbad181 : badMod14 (sigmaPE 181 e181) = false := hbad_of_dvd _ hsig181_dvd
  have he23_cases : e23 = 2 ∨ e23 = 4 ∨ e23 = 6 := by
    interval_cases e23
    · exfalso; exact absurd hbad23 (by decide)
    · left; rfl
    · exfalso; exact absurd hbad23 (by decide)
    · right; left; rfl
    · exfalso; exact absurd hbad23 (by decide)
    · right; right; rfl
  have he181_cases : e181 = 1 ∨ e181 = 3 := by
    interval_cases e181
    · left; rfl
    · exfalso; exact absurd hbad181 (by decide)
    · right; rfl
    · exfalso; exact absurd hbad181 (by decide)
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  have he_pair : (e23 = 2 ∧ e181 = 1) ∨ (e23 = 2 ∧ e181 = 3) ∨ (e23 = 4 ∧ e181 = 1) ∨ (e23 = 6 ∧ e181 = 1) := by
    rcases he23_cases with rfl | rfl | rfl <;> rcases he181_cases with rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · exfalso
      have hle : 525 * 23 ^ 4 * 181 ^ 3 * 191 * 193 * 197 ≤ n := by
        rw [hn_def]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (le_trans hp1_191 hp1_le_pow))
          (le_trans hp2_193 hp2_le_pow)) (le_trans hp3_197 hp3_le_pow)
      have hbig : LIMIT ≤ 525 * 23 ^ 4 * 181 ^ 3 * 191 * 193 * 197 := by norm_num [LIMIT]
      omega
    · right; right; right; exact ⟨rfl, rfl⟩
    · exfalso
      have hle : 525 * 23 ^ 6 * 181 ^ 3 * 191 * 193 * 197 ≤ n := by
        rw [hn_def]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (le_trans hp1_191 hp1_le_pow))
          (le_trans hp2_193 hp2_le_pow)) (le_trans hp3_197 hp3_le_pow)
      have hbig : LIMIT ≤ 525 * 23 ^ 6 * 181 ^ 3 * 191 * 193 * 197 := by norm_num [LIMIT]
      omega
  have he23_ge2 : 2 ≤ e23 := by rcases he_pair with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hQ2_le : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) he23_ge2
  have h181_le : 181 ≤ 181 ^ e181 := by
    calc 181 = 181 ^ 1 := (pow_one 181).symm
      _ ≤ 181 ^ e181 := Nat.pow_le_pow_right (by omega) he181_lo
  have ha1_le3 : a1 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a1 := by omega
    have hpow : 191 ^ 4 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_191 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 525 * 23 ^ 2 * 181 * 191 ^ 4 * 193 * 197 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h181_le) hpow)
        (le_trans hp2_193 hp2_le_pow)) (le_trans hp3_197 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 181 * 191 ^ 4 * 193 * 197 := by norm_num [LIMIT]
    omega
  have ha2_le3 : a2 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a2 := by omega
    have hpow : 193 ^ 4 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp2_193 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 525 * 23 ^ 2 * 181 * 191 * 193 ^ 4 * 197 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h181_le)
        (le_trans hp1_191 hp1_le_pow)) hpow) (le_trans hp3_197 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 181 * 191 * 193 ^ 4 * 197 := by norm_num [LIMIT]
    omega
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ a3 := by omega
    have hpow : 197 ^ 4 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left hp3_197 4) (Nat.pow_le_pow_right (by omega) h4)
    have hle : 525 * 23 ^ 2 * 181 * 191 * 193 * 197 ^ 4 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le) h181_le)
        (le_trans hp1_191 hp1_le_pow)) (le_trans hp2_193 hp2_le_pow)) hpow
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 181 * 191 * 193 * 197 ^ 4 := by norm_num [LIMIT]
    omega
  have ha1_mem : a1 ∈ exps3 := by
    have : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have ha2_mem : a2 ∈ exps3 := by
    have : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hckE : checkSmallDeltaPair e23 e181 = true := by
    rcases he_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact delta14_2_1_ok
    · exact delta14_2_3_ok
    · exact delta14_4_1_ok
    · exact delta14_6_1_ok
  set m0 := 525 * 23 ^ e23 * 181 ^ e181
  set m1 := m0 * p1 ^ a1
  set m2 := m1 * p2 ^ a2
  have hn_eq : n = m2 * p3 ^ a3 := hn_def
  -- Proper divisor deficiency for m1 and m2
  have hm1_def : s1 < 2 * m1 := by
    have hm1_pos : 0 < m1 := by
      dsimp only [m1, m0]
      have : 0 < 23 ^ e23 := by positivity
      have : 0 < 181 ^ e181 := by positivity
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
    have hl1 : m1 = ([(3, 1), (5, 2), (7, 1), (23, e23), (181, e181), (p1, a1)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m1, m0]; simp; ring
    have hl1_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, e23), (181, e181), (p1, a1)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · dsimp only; decide
      · dsimp only; norm_num
      · exact hp1_p
    have hl1_pw : ([(3, 1), (5, 2), (7, 1), (23, e23), (181, e181), (p1, a1)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig1 : ∑ d ∈ m1.divisors, d = s1 := by
      rw [hl1, sum_divisors_list_prod _ hl1_pr hl1_pw]
      dsimp only [s1, s0]
      have h3 : sigmaPE 3 1 = 4 := by decide
      have h5 : sigmaPE 5 2 = 31 := by decide
      have h7 : sigmaPE 7 1 = 8 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3, h5, h7]
      ring
    rw [hsig1] at hdef1; exact hdef1
  have hm2_def : s2 < 2 * m2 := by
    have hm2_pos : 0 < m2 := by
      dsimp only [m2, m1, m0]
      have : 0 < 23 ^ e23 := by positivity
      have : 0 < 181 ^ e181 := by positivity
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
    have hl2 : m2 = ([(3, 1), (5, 2), (7, 1), (23, e23), (181, e181), (p1, a1), (p2, a2)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
      dsimp only [m2, m1, m0]; simp; ring
    have hl2_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, e23), (181, e181), (p1, a1), (p2, a2)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · dsimp only; decide
      · dsimp only; norm_num
      · exact hp1_p
      · exact hp2_p
    have hl2_pw : ([(3, 1), (5, 2), (7, 1), (23, e23), (181, e181), (p1, a1), (p2, a2)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
      simp [List.pairwise_cons]; omega
    have hsig2 : ∑ d ∈ m2.divisors, d = s2 := by
      rw [hl2, sum_divisors_list_prod _ hl2_pr hl2_pw]
      dsimp only [s2, s1, s0]
      have h3 : sigmaPE 3 1 = 4 := by decide
      have h5 : sigmaPE 5 2 = 31 := by decide
      have h7 : sigmaPE 7 1 = 8 := by decide
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h3, h5, h7]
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
  have hab1 : 2 * m1 * (p1 + 1) * (p1 + 3) < s1 * (p1 + 2) * (p1 + 4) := by
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := p1 + 2) (by omega) hp12 a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := p1 + 4) (by omega) (by omega) a3
    have hprod := Nat.mul_lt_mul_of_lt_of_lt h2 h3
    have hs1_pos : 0 < s1 := by
      dsimp only [s1, s0]
      have := sigmaPE_pos 23 e23; have := sigmaPE_pos 181 e181; have := sigmaPE_pos p1 a1; positivity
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
      have := sigmaPE_pos 23 e23; have := sigmaPE_pos 181 e181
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
  have hp1_mem : p1 ∈ primesP1 := mem_primesP1 hp1_p hp1_191 hp1_lt
  have hck1 : checkP1A1 m0 s0 p1 a1 = true := by
    unfold checkSmallDeltaPair at hckE
    exact List.all_eq_true.mp (List.all_eq_true.mp hckE p1 hp1_mem) a1 ha1_mem
  unfold checkP1A1 at hck1
  dsimp only at hck1
  rw [if_neg (by dsimp only [m1] at hlim1; clear * - hlim1; omega), if_neg (by rw [hbad1]; decide)] at hck1
  have hcond1 : (!(decide (s1 < 2 * m1)) || !(decide (2 * m1 * (p1 + 1) * (p1 + 3) < s1 * (p1 + 2) * (p1 + 4)))) = false := by
    rw [decide_eq_true hm1_def, decide_eq_true hab1]; rfl
  rw [if_neg (by rw [hcond1]; decide)] at hck1
  rcases hp1_odd with ⟨u1, hu1⟩
  rcases hp2_odd with ⟨u2, hu2⟩
  set k := (p2 - (p1 + 2)) / 2
  have hp2_eq_k : p1 + 2 + 2 * k = p2 := by dsimp only [k]; omega
  have hk_lt : k < 0 + ((1264 - (p1 + 2)) / 2 + 1) := by dsimp only [k]; omega
  have hck_p2 : checkP2At m1 s1 p2 = true := by
    have h := checkP2Range_sound 11 0 ((1264 - (p1 + 2)) / 2 + 1) k hck1 (Nat.zero_le k) hk_lt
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
  exact leaf14_no_sol hck2 hm2_def hab2 hp23 ha3_pos ha3_le3 (by rw [← hn_eq]; exact hn_lt) heq_sig

/- ### Part 6: `Δ ≥ 18` symmetric prime-power lifting (`e23 ≥ 2` and `e23 = 1`) -/

private lemma big_delta_cov_eQ_ge2
    {e23 e181 a1 a2 a3 p1 p2 p3 n Delta : ℕ}
    (he23_ge2 : 2 ≤ e23) (he181_lo : 1 ≤ e181)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_191 : 191 ≤ p1) (hp2_193 : 193 ≤ p2) (hp3_197 : 197 ≤ p3)
    (hp1_lt : p1 < 438) (hp2_lt : p2 < 1265)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_def : n = 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDelta_ge : 18 ≤ Delta)
    (hDelta_ratio : 57 * Delta < n) :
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
  have hp3_lt : p3 < 539654464 := by
    by_contra hge
    have h23 : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) he23_ge2
    have h181 : 181 ≤ 181 ^ e181 := by
      calc 181 = 181 ^ 1 := (pow_one 181).symm
        _ ≤ 181 ^ e181 := Nat.pow_le_pow_right (by omega) he181_lo
    have hle : 525 * 23 ^ 2 * 181 * 191 * 193 * 539654464 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h23) h181)
        (le_trans hp1_191 hp1_le_pow)) (le_trans hp2_193 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 2 * 181 * 191 * 193 * 539654464 := by norm_num [LIMIT]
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
  have hndvd_A1_181 : ∀ d ∈ A1, ¬ 181 ∣ d := by
    intro d hd h181
    rcases hA1_mem d hd with ⟨x, hx, j, _, rfl⟩
    rcases (by norm_num : Nat.Prime 181).dvd_mul.mp h181 with hx181 | hj181
    · exact absurd (dvd_trans hx181 (hA0_div x hx).1) (by decide)
    · exact absurd ((by norm_num : Nat.Prime 181).dvd_of_dvd_pow hj181) (by decide)
  obtain ⟨A2, hA2_mem, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (A := A1) (L := 18) (p := 181) (by decide) (by decide)
      hndvd_A1_181 (by omega) (by rw [hA1_sum]; exact hA1_cov) e181
  have hsig181_ge : 182 ≤ sigmaPE 181 e181 := sigmaPE_ge_add_one he181_lo
  have hSA2_ge : 47001682 ≤ ∑ d ∈ A2, d := by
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
  have hsig1_ge : 192 ≤ sigmaPE p1 a1 := le_trans (by omega) (sigmaPE_ge_add_one ha1_pos)
  have hSA3_ge : 9024322944 ≤ ∑ d ∈ A3, d := by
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
  have hsig2_ge : 194 ≤ sigmaPE p2 a2 := le_trans (by omega) (sigmaPE_ge_add_one ha2_pos)
  have hSA4_ge : 1750718651136 ≤ ∑ d ∈ A4, d := by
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
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow 23 hj)) (Nat.pow_dvd_pow 181 hk))
        (Nat.pow_dvd_pow p1 hm)) (Nat.pow_dvd_pow p2 hr)) (Nat.pow_dvd_pow p3 ht)
    · have hpos : 0 < 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        have : 0 < 23 ^ e23 := by positivity
        have : 0 < 181 ^ e181 := by positivity
        have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
        have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
        have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
        positivity
      have hpow_le : 23 ^ j * 181 ^ k * p1 ^ m * p2 ^ r * p3 ^ t ≤
          23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) hj) (Nat.pow_le_pow_right (by omega) hk))
          (Nat.pow_le_pow_right (by omega) hm)) (Nat.pow_le_pow_right (by omega) hr))
          (Nat.pow_le_pow_right (by omega) ht)
      calc x * 23 ^ j * 181 ^ k * p1 ^ m * p2 ^ r * p3 ^ t
          = x * (23 ^ j * 181 ^ k * p1 ^ m * p2 ^ r * p3 ^ t) := by ring
        _ ≤ x * (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left x hpow_le
        _ < 525 * (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_right hx_lt hpos
        _ = 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
  have hS5_ge : n ≤ 2 * (∑ d ∈ A5, d) := by
    have hsum_eq : ∑ d ∈ A5, d =
        467 * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hA5_sum, hA4_sum, hA3_sum, hA2_sum, hA1_sum]
    rw [hn_def, hsum_eq]
    have h525 : 525 ≤ 2 * 467 := by decide
    have h23 : 23 ^ e23 ≤ sigmaPE 23 e23 := sigmaPE_ge_pow 23 e23
    have h181 : 181 ^ e181 ≤ sigmaPE 181 e181 := sigmaPE_ge_pow 181 e181
    have h1 : p1 ^ a1 ≤ sigmaPE p1 a1 := sigmaPE_ge_pow p1 a1
    have h2 : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
    have h3 : p3 ^ a3 ≤ sigmaPE p3 a3 := sigmaPE_ge_pow p3 a3
    calc 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
        ≤ (2 * 467) * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h525 h23) h181) h1) h2) h3
      _ = 2 * (467 * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
  have hDelta_le : Delta ≤ (∑ d ∈ A5, d) - 18 := by
    have hSA5_big : 1750718651136 ≤ ∑ d ∈ A5, d := by
      rw [hA5_sum]; exact le_trans hSA4_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
    omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Delta hDelta_ge (by rw [← hA5_sum]; exact hDelta_le)
  exact ⟨T, Finset.Subset.trans hT_sub hA5_sub, hT_sum⟩

private lemma big_delta_cov_eQ_eq1
    {e181 a1 a2 a3 p1 p2 p3 n Delta : ℕ}
    (he181_lo : 1 ≤ e181)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_191 : 191 ≤ p1) (hp2_193 : 193 ≤ p2) (hp3_197 : 197 ≤ p3)
    (hp1_lt : p1 < 438) (hp2_lt : p2 < 1265)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_def : n = 12075 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hAb_raw : 2 * (12075 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      23808 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDelta_ge : 18 ≤ Delta)
    (hDelta_ratio : 57 * Delta < n) :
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
  set C0 := properDivs12075.toFinset
  obtain ⟨hC0_div, hC0_sum, hC0_cov⟩ := seed12075_cov
  have hndvd_C0_181 : ∀ d ∈ C0, ¬ 181 ∣ d := by
    intro d hd h181
    exact absurd (dvd_trans h181 (hC0_div d hd).1) (by decide)
  obtain ⟨C1, hC1_mem, hC1_sum, hC1_cov⟩ :=
    cover_mul_prime_pow_sym (A := C0) (L := 18) (p := 181) (by decide) (by decide)
      hndvd_C0_181 (by rw [hC0_sum]; norm_num)
      (by rw [hC0_sum]; exact hC0_cov) e181
  rw [hC0_sum] at hC1_sum hC1_cov
  have hsig181_ge : 182 ≤ sigmaPE 181 e181 := sigmaPE_ge_add_one he181_lo
  have hSC1_ge : 2135406 ≤ ∑ d ∈ C1, d := by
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
  have hsig1_ge : 192 ≤ sigmaPE p1 a1 := le_trans (by omega) (sigmaPE_ge_add_one ha1_pos)
  have hSC2_ge : 409997952 ≤ ∑ d ∈ C2, d := by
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
  have hsig2_ge : 194 ≤ sigmaPE p2 a2 := le_trans (by omega) (sigmaPE_ge_add_one ha2_pos)
  have hSC3_ge : 79539602688 ≤ ∑ d ∈ C3, d := by
    rw [hC3_sum]; nlinarith
  set P := 181 ^ e181 * p1 ^ a1 * p2 ^ a2
  have hSC3_ge_P : 11733 * P ≤ ∑ d ∈ C3, d := by
    rw [hC3_sum, hC2_sum, hC1_sum]
    dsimp only [P]
    have h181 := sigmaPE_ge_pow 181 e181
    have h1 := sigmaPE_ge_pow p1 a1
    have h2 := sigmaPE_ge_pow p2 a2
    calc 11733 * (181 ^ e181 * p1 ^ a1 * p2 ^ a2)
        = 11733 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 := by ring
      _ ≤ 11733 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 11733 h181) h1) h2
  have hstep_p3 : 2 * 18 + p3 * 18 ≤ (∑ d ∈ C3, d) + 1 := by
    by_cases hP_ge : 11271667 ≤ P
    · have hprod_lt : 12075 * P * p3 < LIMIT := by
        have hle : 12075 * P * p3 ≤ n := by
          rw [hn_def]; dsimp only [P]
          have : 12075 * (181 ^ e181 * p1 ^ a1 * p2 ^ a2) * p3 =
              12075 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 := by ring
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
      have h181_le : 181 ≤ 181 ^ e181 := by
        calc 181 = 181 ^ 1 := (pow_one 181).symm
          _ ≤ 181 ^ e181 := Nat.pow_le_pow_right (by omega) he181_lo
      have he181_eq : e181 = 1 := by
        by_contra hne
        have hge : 2 ≤ e181 := by omega
        have h1 : 181 ^ 2 * 191 * 193 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hge)
            (le_trans hp1_191 hp1_le_pow)) (le_trans hp2_193 hp2_le_pow)
        have h2 : 11271667 ≤ 181 ^ 2 * 191 * 193 := by norm_num
        omega
      have ha1_eq : a1 = 1 := by
        by_contra hne
        have hge : 2 ≤ a1 := by omega
        have hpow : 191 ^ 2 ≤ p1 ^ a1 :=
          le_trans (Nat.pow_le_pow_left hp1_191 2) (Nat.pow_le_pow_right (by omega) hge)
        have h1 : 181 * 191 ^ 2 * 193 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul h181_le hpow) (le_trans hp2_193 hp2_le_pow)
        have h2 : 11271667 ≤ 181 * 191 ^ 2 * 193 := by norm_num
        omega
      have ha2_eq : a2 = 1 := by
        by_contra hne
        have hge : 2 ≤ a2 := by omega
        have hpow : 193 ^ 2 ≤ p2 ^ a2 :=
          le_trans (Nat.pow_le_pow_left hp2_193 2) (Nat.pow_le_pow_right (by omega) hge)
        have h1 : 181 * 191 * 193 ^ 2 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul h181_le (le_trans hp1_191 hp1_le_pow)) hpow
        have h2 : 11271667 ≤ 181 * 191 * 193 ^ 2 := by norm_num
        omega
      have hP_eq : P = 181 * p1 * p2 := by
        dsimp only [P]; rw [he181_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]
      have hp1p2_le : p1 * p2 ≤ 62274 := by
        have h1 : 181 * (p1 * p2) < 11271667 := by
          calc 181 * (p1 * p2) = 181 * p1 * p2 := by ring
            _ = P := hP_eq.symm
            _ < 11271667 := hP_lt'
        omega
      have hp2_lt438 : p2 < 438 := by
        by_contra hge
        have h1 : 191 * 438 ≤ p1 * p2 := Nat.mul_le_mul hp1_191 (by omega)
        omega
      have hckP := List.all_eq_true.mp (List.all_eq_true.mp smallP_ok p1
        (mem_primesP1 hp1_p hp1_191 hp1_lt)) p2 (mem_primesP1 hp2_p (by omega) hp2_lt438)
      dsimp only [checkSmallPPair] at hckP
      have hcondP : (p2 ≤ p1 || 62274 < p1 * p2) = false := by
        rw [decide_eq_false (by clear * - hp12; omega), decide_eq_false (by clear * - hp1p2_le; omega)]; rfl
      rw [if_neg (by rw [hcondP]; decide)] at hckP
      set dpre := 12075 * 181 * p1 * p2
      set spre := 23808 * 182 * (p1 + 1) * (p2 + 1)
      rcases Bool.or_eq_true_iff.mp hckP with hab_pre | hcap_p3
      · exfalso
        have h1 := of_decide_eq_true hab_pre
        have hd_pos : 0 < dpre := by dsimp only [dpre]; positivity
        have hd_dvd : dpre ∣ n := ⟨p3 ^ a3, by
          rw [hn_def, he181_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]⟩
        have hd_lt : dpre < n := by
          have hgt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) hp3_le_pow
          calc dpre = dpre * 1 := (mul_one dpre).symm
            _ < dpre * p3 ^ a3 := Nat.mul_lt_mul_of_pos_left hgt1 hd_pos
            _ = n := by rw [hn_def, he181_eq, ha1_eq, ha2_eq, pow_one, pow_one, pow_one]
        have hdef_pre : ∑ d ∈ dpre.divisors, d < 2 * dpre :=
          sum_divisors_lt_of_deficient hd_pos (hDef dpre (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hl_pre : dpre = ([(3, 1), (5, 2), (7, 1), (23, 1), (181, 1), (p1, 1), (p2, 1)].map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
          dsimp only [dpre]; simp; ring
        have hl_pr : ∀ x ∈ ([(3, 1), (5, 2), (7, 1), (23, 1), (181, 1), (p1, 1), (p2, 1)] : List (ℕ × ℕ)), x.1.Prime := by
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
        have hl_pw : ([(3, 1), (5, 2), (7, 1), (23, 1), (181, 1), (p1, 1), (p2, 1)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
          simp [List.pairwise_cons]; omega
        have hsig_pre : ∑ d ∈ dpre.divisors, d = spre := by
          rw [hl_pre, sum_divisors_list_prod _ hl_pr hl_pw]
          dsimp only [spre]
          have h3 : sigmaPE 3 1 = 4 := by decide
          have h5 : sigmaPE 5 2 = 31 := by decide
          have h7 : sigmaPE 7 1 = 8 := by decide
          have h23 : sigmaPE 23 1 = 24 := by decide
          have h181 : sigmaPE 181 1 = 182 := by decide
          have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
          have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            h3, h5, h7, h23, h181, hs1, hs2]
          ring
        rw [hsig_pre] at hdef_pre
        omega
      · have h1 := of_decide_eq_true hcap_p3
        have hp3_lt_10M : p3 < 10000000 := by
          by_contra hge
          have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 10000000) (by norm_num) (by clear * - hge; omega) a3
          have hsub : (10000000 : ℕ) - 1 = 9999999 := by norm_num
          rw [hsub] at h3
          have hsig1 : ∀ q : ℕ, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
          have hAb' : 2 * (dpre * p3 ^ a3) < spre * sigmaPE p3 a3 := by
            rw [he181_eq, ha1_eq, ha2_eq, hsig1, hsig1, hsig1, pow_one, pow_one, pow_one] at hAb_raw
            exact hAb_raw
          have hmul : (2 * (dpre * p3 ^ a3)) * 9999999 < (2 * (dpre * p3 ^ a3)) * 9999999 := by
            calc (2 * (dpre * p3 ^ a3)) * 9999999
                < (spre * sigmaPE p3 a3) * 9999999 := Nat.mul_lt_mul_of_pos_right hAb' (by norm_num)
              _ = spre * (sigmaPE p3 a3 * 9999999) := by ring
              _ < spre * (p3 ^ a3 * 10000000) := Nat.mul_lt_mul_of_pos_left h3 (by dsimp only [spre]; positivity)
              _ = (spre * 10000000) * p3 ^ a3 := by ring
              _ ≤ (2 * dpre * 9999999) * p3 ^ a3 := Nat.mul_le_mul_right _ h1
              _ = (2 * (dpre * p3 ^ a3)) * 9999999 := by ring
          exact lt_irrefl _ hmul
        clear * - hp3_lt_10M hSC3_ge; omega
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
        (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow 181 hk))
        (Nat.pow_dvd_pow p1 hm)) (Nat.pow_dvd_pow p2 hr)) (Nat.pow_dvd_pow p3 ht)
    · have hpos : 0 < 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        have : 0 < 181 ^ e181 := by positivity
        have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
        have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
        have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
        positivity
      have hpow_le : 181 ^ k * p1 ^ m * p2 ^ r * p3 ^ t ≤
          181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_le_pow_right (by omega) hm))
          (Nat.pow_le_pow_right (by omega) hr)) (Nat.pow_le_pow_right (by omega) ht)
      calc x * 181 ^ k * p1 ^ m * p2 ^ r * p3 ^ t
          = x * (181 ^ k * p1 ^ m * p2 ^ r * p3 ^ t) := by ring
        _ ≤ x * (181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left x hpow_le
        _ < 12075 * (181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_right hx_lt hpos
        _ = 12075 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
  have hS4_ge : n ≤ 2 * (∑ d ∈ C4, d) := by
    have hsum_eq : ∑ d ∈ C4, d =
        11733 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hC4_sum, hC3_sum, hC2_sum, hC1_sum]
    rw [hn_def, hsum_eq]
    have h12075 : 12075 ≤ 2 * 11733 := by norm_num
    have h181 : 181 ^ e181 ≤ sigmaPE 181 e181 := sigmaPE_ge_pow 181 e181
    have h1 : p1 ^ a1 ≤ sigmaPE p1 a1 := sigmaPE_ge_pow p1 a1
    have h2 : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
    have h3 : p3 ^ a3 ≤ sigmaPE p3 a3 := sigmaPE_ge_pow p3 a3
    calc 12075 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
        ≤ (2 * 11733) * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h12075 h181) h1) h2) h3
      _ = 2 * (11733 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
  have hDelta_le : Delta ≤ (∑ d ∈ C4, d) - 18 := by
    have hSC4_big : 79539602688 ≤ ∑ d ∈ C4, d := by
      rw [hC4_sum]; exact le_trans hSC3_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
    omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hC4_cov Delta hDelta_ge (by rw [← hC4_sum]; exact hDelta_le)
  exact ⟨T, Finset.Subset.trans hT_sub hC4_sub, hT_sum⟩

/- ### Part 7: Main box-closure theorem -/

private theorem main_proof :
    H3Box2 := by
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ ⟨hpr_all, hpw_all⟩ n hn_lt hWeird hDef
  -- Unpack fixed prefix xs = [(3,1), (5,2), (7,1), (23,e23), (181,e181)]
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨q3, e3⟩, xs1, h3, hslots1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots1 with ⟨⟨q5, e5⟩, xs2, h5, hslots2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots2 with ⟨⟨q7, e7⟩, xs3, h7, hslots3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots3 with ⟨⟨q23, e23⟩, xs4, h23, hslots4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots4 with ⟨⟨q181, e181⟩, xs5, h181, hslots5, rfl⟩
  have hxs5 : xs5 = [] := List.forall₂_nil_left_iff.mp hslots5
  subst hxs5
  rcases h3 with ⟨_, hq3, _, he3⟩
  rcases h5 with ⟨_, hq5, _, he5⟩
  rcases h7 with ⟨_, hq7, _, he7⟩
  rcases h23 with ⟨_, hq23, he23_lo, _⟩
  rcases h181 with ⟨_, hq181, he181_lo, _⟩
  dsimp only at hq3 he3 hq5 he5 hq7 he7 hq23 he23_lo hq181 he181_lo
  have hq3' : q3 = 3 := hq3.symm; subst hq3'
  have he3' : e3 = 1 := (he3 rfl).symm; subst he3'
  have hq5' : q5 = 5 := hq5.symm; subst hq5'
  have he5' : e5 = 2 := (he5 rfl).symm; subst he5'
  have hq7' : q7 = 7 := hq7.symm; subst hq7'
  have he7' : e7 = 1 := (he7 rfl).symm; subst he7'
  have hq23' : q23 = 23 := hq23.symm; subst hq23'
  have hq181' : q181 = 181 := hq181.symm; subst hq181'
  -- Unpack 3-prime tail ys = [(p1,a1), (p2,a2), (p3,a3)]
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_ge183, _, hp1_p, hp1_odd, ha1_pos,
    hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  -- Exact first admissible tail (191, 193, 197)
  have hp1_191 : 191 ≤ p1 := by
    by_contra hlt
    have : p1 < 191 := by omega
    interval_cases p1 <;> exact absurd hp1_p (by norm_num)
  have hp2_193 : 193 ≤ p2 := by omega
  have hp3_197 : 197 ≤ p3 := by
    by_contra hlt
    have : p3 = 195 ∨ p3 = 196 := by omega
    rcases this with rfl | rfl <;> exact absurd hp3_p (by norm_num)
  -- Express n and sigma(n) cleanly
  have hn_list : n = (([(3, 1), (5, 2), (7, 1), (23, e23), (181, e181)] ++
      [(p1, a1), (p2, a2), (p3, a3)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_def : n = 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_list]; simp; ring
  have hsig_n : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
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
      have : 0 < 181 ^ e181 := by positivity
      have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
      have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
      have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
      positivity
    exact sum_divisors_gt_of_abundant hn_pos hWeird.1
  have hsig_gt : 2 * (525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      992 * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_def, ← hsig_n]; exact hAb_div
  -- Strict ordered caps p1 < 438, p2 < 1265, and global ratio 57 * Delta < n
  have hQ_ub : sigmaPE 23 e23 * 22 < 23 ^ e23 * 23 :=
    sigmaPE_mul_sub_lt_of_le (p := 23) (b := 23) (by decide) le_rfl e23
  have h181_ub : sigmaPE 181 e181 * 180 < 181 ^ e181 * 181 :=
    sigmaPE_mul_sub_lt_of_le (p := 181) (b := 181) (by decide) le_rfl e181
  have hp1_lt : p1 < 438 := by
    by_contra hge
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 438) (by decide) (by omega) a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 440) (by decide) (by omega) a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 442) (by decide) (by omega) a3
    have hprod : (sigmaPE 23 e23 * 22) * (sigmaPE 181 e181 * 180) *
        (sigmaPE p1 a1 * 437) * (sigmaPE p2 a2 * 439) * (sigmaPE p3 a3 * 441) <
        (23 ^ e23 * 23) * (181 ^ e181 * 181) *
        (p1 ^ a1 * 438) * (p2 ^ a2 * 440) * (p3 ^ a3 * 442) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt hQ_ub h181_ub) h1) h2) h3
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 992)
    have h2' := Nat.mul_lt_mul_of_pos_right hsig_gt (by norm_num : 0 < 22 * 180 * 437 * 439 * 441)
    have hconst : 992 * 23 * 181 * 438 * 440 * 442 ≤ 2 * 525 * (22 * 180 * 437 * 439 * 441) := by norm_num
    have h3' : 2 * (525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (22 * 180 * 437 * 439 * 441) <
        2 * (525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (22 * 180 * 437 * 439 * 441) := by
      calc _ < (992 * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
              (22 * 180 * 437 * 439 * 441) := h2'
        _ = 992 * ((sigmaPE 23 e23 * 22) * (sigmaPE 181 e181 * 180) *
              (sigmaPE p1 a1 * 437) * (sigmaPE p2 a2 * 439) * (sigmaPE p3 a3 * 441)) := by ring
        _ < 992 * ((23 ^ e23 * 23) * (181 ^ e181 * 181) *
              (p1 ^ a1 * 438) * (p2 ^ a2 * 440) * (p3 ^ a3 * 442)) := h1'
        _ = (992 * 23 * 181 * 438 * 440 * 442) *
              (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (2 * 525 * (22 * 180 * 437 * 439 * 441)) *
              (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ hconst
        _ = 2 * (525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
              (22 * 180 * 437 * 439 * 441) := by ring
    exact lt_irrefl _ h3'
  have hp2_lt : p2 < 1265 := by
    by_contra hge
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 191) (by decide) hp1_191 a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 1265) (by norm_num) (by omega) a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 1267) (by norm_num) (by omega) a3
    have hsub2 : (1265 : ℕ) - 1 = 1264 := by norm_num
    have hsub3 : (1267 : ℕ) - 1 = 1266 := by norm_num
    rw [hsub2] at h2; rw [hsub3] at h3
    have hprod : (sigmaPE 23 e23 * 22) * (sigmaPE 181 e181 * 180) *
        (sigmaPE p1 a1 * 190) * (sigmaPE p2 a2 * 1264) * (sigmaPE p3 a3 * 1266) <
        (23 ^ e23 * 23) * (181 ^ e181 * 181) *
        (p1 ^ a1 * 191) * (p2 ^ a2 * 1265) * (p3 ^ a3 * 1267) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt hQ_ub h181_ub) h1) h2) h3
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 992)
    have h2' := Nat.mul_lt_mul_of_pos_right hsig_gt (by norm_num : 0 < 22 * 180 * 190 * 1264 * 1266)
    have hconst : 992 * 23 * 181 * 191 * 1265 * 1267 ≤ 2 * 525 * (22 * 180 * 190 * 1264 * 1266) := by norm_num
    have h3' : 2 * (525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (22 * 180 * 190 * 1264 * 1266) <
        2 * (525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (22 * 180 * 190 * 1264 * 1266) := by
      calc _ < (992 * sigmaPE 23 e23 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
              (22 * 180 * 190 * 1264 * 1266) := h2'
        _ = 992 * ((sigmaPE 23 e23 * 22) * (sigmaPE 181 e181 * 180) *
              (sigmaPE p1 a1 * 190) * (sigmaPE p2 a2 * 1264) * (sigmaPE p3 a3 * 1266)) := by ring
        _ < 992 * ((23 ^ e23 * 23) * (181 ^ e181 * 181) *
              (p1 ^ a1 * 191) * (p2 ^ a2 * 1265) * (p3 ^ a3 * 1267)) := h1'
        _ = (992 * 23 * 181 * 191 * 1265 * 1267) *
              (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (2 * 525 * (22 * 180 * 190 * 1264 * 1266)) *
              (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ hconst
        _ = 2 * (525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
              (22 * 180 * 190 * 1264 * 1266) := by ring
    exact lt_irrefl _ h3'
  -- Excess Delta = sigma(n) - 2*n and 57 * Delta < n
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_ratio : 57 * Delta < n := by
    have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 191) (by decide) hp1_191 a1
    have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 193) (by decide) hp2_193 a2
    have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 197) (by decide) hp3_197 a3
    have hprod : (sigmaPE 23 e23 * 22) * (sigmaPE 181 e181 * 180) *
        (sigmaPE p1 a1 * 190) * (sigmaPE p2 a2 * 192) * (sigmaPE p3 a3 * 196) <
        (23 ^ e23 * 23) * (181 ^ e181 * 181) *
        (p1 ^ a1 * 191) * (p2 ^ a2 * 193) * (p3 ^ a3 * 197) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt hQ_ub h181_ub) h1) h2) h3
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 992 * 57)
    have hconst : 992 * 57 * 23 * 181 * 191 * 193 * 197 ≤ 115 * 525 * (22 * 180 * 190 * 192 * 196) := by norm_num
    have h57 : (57 * (∑ d ∈ n.divisors, d)) * (22 * 180 * 190 * 192 * 196) <
        (115 * n) * (22 * 180 * 190 * 192 * 196) := by
      calc (57 * (∑ d ∈ n.divisors, d)) * (22 * 180 * 190 * 192 * 196)
          = (992 * 57) * ((sigmaPE 23 e23 * 22) * (sigmaPE 181 e181 * 180) *
              (sigmaPE p1 a1 * 190) * (sigmaPE p2 a2 * 192) * (sigmaPE p3 a3 * 196)) := by rw [hsig_n]; ring
        _ < (992 * 57) * ((23 ^ e23 * 23) * (181 ^ e181 * 181) *
              (p1 ^ a1 * 191) * (p2 ^ a2 * 193) * (p3 ^ a3 * 197)) := h1'
        _ = (992 * 57 * 23 * 181 * 191 * 193 * 197) *
              (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (115 * 525 * (22 * 180 * 190 * 192 * 196)) *
              (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ hconst
        _ = (115 * n) * (22 * 180 * 190 * 192 * 196) := by rw [hn_def]; ring
    have hlt := Nat.lt_of_mul_lt_mul_right h57
    dsimp only [Delta]; omega
  -- Global exponent bounds e23 <= 6, e181 <= 4
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by
    calc p1 = p1 ^ 1 := (pow_one p1).symm
      _ ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by
    calc p3 = p3 ^ 1 := (pow_one p3).symm
      _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_pos
  have h181_le : 181 ≤ 181 ^ e181 := by
    calc 181 = 181 ^ 1 := (pow_one 181).symm
      _ ≤ 181 ^ e181 := Nat.pow_le_pow_right (by omega) he181_lo
  have h23_le : 23 ≤ 23 ^ e23 := by
    calc 23 = 23 ^ 1 := (pow_one 23).symm
      _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) he23_lo
  have he23_le6 : e23 ≤ 6 := by
    by_contra hgt
    have h7 : 7 ≤ e23 := by omega
    have hle : 525 * 23 ^ 7 * 181 * 191 * 193 * 197 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by omega) h7)) h181_le)
        (le_trans hp1_191 hp1_le_pow)) (le_trans hp2_193 hp2_le_pow)) (le_trans hp3_197 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 ^ 7 * 181 * 191 * 193 * 197 := by norm_num [LIMIT]
    omega
  have he181_le4 : e181 ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ e181 := by omega
    have hle : 525 * 23 * 181 ^ 5 * 191 * 193 * 197 ≤ n := by
      rw [hn_def]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 525 h23_le) (Nat.pow_le_pow_right (by omega) h5))
        (le_trans hp1_191 hp1_le_pow)) (le_trans hp2_193 hp2_le_pow)) (le_trans hp3_197 hp3_le_pow)
    have hbig : LIMIT ≤ 525 * 23 * 181 ^ 5 * 191 * 193 * 197 := by norm_num [LIMIT]
    omega
  -- Parity: 32 | 992 | sigma(n) and Odd n => Delta % 4 = 2
  have hn_odd : Odd n := by
    rw [hn_def]
    exact (((((by decide : Odd 525).mul ((by decide : Odd 23).pow)).mul
      ((by decide : Odd 181).pow)).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow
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
        big_delta_cov_eQ_ge2 he23_2 he181_lo ha1_pos ha2_pos ha3_pos
          hp1_p hp2_p hp3_p hp1_191 hp2_193 hp3_197 hp1_lt hp2_lt hp12 hp23
          hn_def hn_lt hD18 hDelta_ratio
      exact weird_contradiction_of_cover hWeird hT_sub hT_sum
    · have he23_1 : e23 = 1 := by omega
      have hn_def1 : n = 12075 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        rw [hn_def, he23_1, pow_one]
      have hAb_raw1 : 2 * (12075 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          23808 * sigmaPE 181 e181 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        have hs23 : sigmaPE 23 1 = 24 := by decide
        have h := hsig_gt
        rw [he23_1, pow_one, hs23] at h
        exact h
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        big_delta_cov_eQ_eq1 he181_lo ha1_pos ha2_pos ha3_pos
          hp1_p hp2_p hp3_p hp1_191 hp2_193 hp3_197 hp1_lt hp2_lt hp12 hp23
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
        have hpos : 0 < 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
          have : 0 < 23 ^ e23 := by positivity
          have : 0 < 181 ^ e181 := by positivity
          have : 0 < p1 ^ a1 := Nat.pow_pos (by omega)
          have : 0 < p2 ^ a2 := Nat.pow_pos (by omega)
          have : 0 < p3 ^ a3 := Nat.pow_pos (by omega)
          positivity
        have hre : 525 * 23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 =
            525 * (23 ^ e23 * 181 ^ e181 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        rw [hre]; exact Nat.le_mul_of_pos_right 525 hpos
      omega
    rcases hD_cases with h2 | h6 | h10 | h14
    · exact delta2_elim he181_lo he181_le4 hn_def hAb_div h2 hsig_n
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
    · exact delta14_elim he23_lo he23_le6 he181_lo he181_le4
        ha1_pos ha2_pos ha3_pos hp1_p hp2_p hp1_191 hp2_193 hp3_197 hp1_lt hp2_lt
        hp12 hp23 hp1_odd hp2_odd hn_def hn_lt hDef hAb_div h14 hsig_n

end Erdos470Cutoff183P23P181H2

namespace Erdos470Cutoff195P23H3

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
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

/- ### Part 2: Exact tail prime caps, `71 * Δ < n`, prime sieves, and `Δ ∈ {2, 14}` exclusion -/

private def smallDivs29 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private def hasSmallDiv29 (n : ℕ) : Bool :=
  smallDivs29.any (fun d => decide (n % d = 0))

private lemma not_prime_of_hasSmallDiv29 {p : ℕ} (hp : p.Prime) (hgt : 29 < p)
    (hdiv : hasSmallDiv29 p = true) : False := by
  obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
  have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
  have hd_bounds : 2 ≤ d ∧ d ≤ 29 := by
    have : smallDivs29.all (fun x => decide (2 ≤ x) && decide (x ≤ 29)) = true := by decide
    have hx := List.all_eq_true.mp this d hd_mem
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2⟩
  rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl <;> omega

private lemma prime_ge_of_range {p lo hi : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hgt : 29 < lo)
    (hall : (List.range (hi - lo)).all (fun i => hasSmallDiv29 (lo + i)) = true) : hi ≤ p := by
  by_contra hlt
  have hi_mem := List.all_eq_true.mp hall (p - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (p - lo) = p by omega] at hi_mem
  exact not_prime_of_hasSmallDiv29 hp (by omega) hi_mem

private lemma prime_ge_197 {p : ℕ} (hp : p.Prime) (h : 195 ≤ p) : 197 ≤ p :=
  prime_ge_of_range hp h (by decide) (by decide)

private lemma prime_ge_211 {p : ℕ} (hp : p.Prime) (h : 201 ≤ p) : 211 ≤ p :=
  prime_ge_of_range hp h (by decide) (by decide)

private lemma prime_ge_223 {p : ℕ} (hp : p.Prime) (h : 213 ≤ p) : 223 ≤ p :=
  prime_ge_of_range hp h (by decide) (by decide)

private def primesP1 : List ℕ := [197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]

private def primesP2 : List ℕ := [199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]

private def primesP3 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]

private def smallP1 : List ℕ := [197, 199, 211, 223]

private def smallP2 : List ℕ := [199, 211, 223, 227, 229, 233]

private def smallP3 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private lemma primesP1_complete_aux :
    (List.range 124).all (fun i =>
      let p := 197 + i
      primesP1.contains p || hasSmallDiv29 p) = true := by decide +kernel

private lemma primesP2_complete_aux :
    (List.range 212).all (fun i =>
      let p := 199 + i
      primesP2.contains p || hasSmallDiv29 p) = true := by decide +kernel

private lemma primesP3_complete_aux :
    (List.range 680).all (fun i =>
      let p := 211 + i
      primesP3.contains p || hasSmallDiv29 p) = true := by decide +kernel

private lemma smallP1_complete_aux :
    (List.range 28).all (fun i =>
      let p := 197 + i
      smallP1.contains p || hasSmallDiv29 p) = true := by decide +kernel

private lemma smallP2_complete_aux :
    (List.range 40).all (fun i =>
      let p := 199 + i
      smallP2.contains p || hasSmallDiv29 p) = true := by decide +kernel

private lemma smallP3_complete_aux :
    (List.range 78).all (fun i =>
      let p := 211 + i
      smallP3.contains p || hasSmallDiv29 p) = true := by decide +kernel

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (hlo : 197 ≤ p) (hhi : p < 321) : p ∈ primesP1 := by
  have hi : p - 197 ∈ List.range 124 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primesP1_complete_aux (p - 197) hi
  rw [show 197 + (p - 197) = p by omega] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv29 hp (by omega) hdiv)

private lemma mem_primesP2 {p : ℕ} (hp : p.Prime) (hlo : 199 ≤ p) (hhi : p < 411) : p ∈ primesP2 := by
  have hi : p - 199 ∈ List.range 212 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primesP2_complete_aux (p - 199) hi
  rw [show 199 + (p - 199) = p by omega] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv29 hp (by omega) hdiv)

private lemma mem_primesP3 {p : ℕ} (hp : p.Prime) (hlo : 211 ≤ p) (hhi : p < 891) : p ∈ primesP3 := by
  have hi : p - 211 ∈ List.range 680 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primesP3_complete_aux (p - 211) hi
  rw [show 211 + (p - 211) = p by omega] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv29 hp (by omega) hdiv)

private lemma mem_smallP1 {p : ℕ} (hp : p.Prime) (hlo : 197 ≤ p) (hhi : p < 225) : p ∈ smallP1 := by
  have hi : p - 197 ∈ List.range 28 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp smallP1_complete_aux (p - 197) hi
  rw [show 197 + (p - 197) = p by omega] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv29 hp (by omega) hdiv)

private lemma mem_smallP2 {p : ℕ} (hp : p.Prime) (hlo : 199 ≤ p) (hhi : p < 239) : p ∈ smallP2 := by
  have hi : p - 199 ∈ List.range 40 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp smallP2_complete_aux (p - 199) hi
  rw [show 199 + (p - 199) = p by omega] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv29 hp (by omega) hdiv)

private lemma mem_smallP3 {p : ℕ} (hp : p.Prime) (hlo : 211 ≤ p) (hhi : p < 289) : p ∈ smallP3 := by
  have hi : p - 211 ∈ List.range 78 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp smallP3_complete_aux (p - 211) hi
  rw [show 211 + (p - 211) = p by omega] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv29 hp (by omega) hdiv)

private lemma prime_23 : Nat.Prime 23 := by decide

private lemma tail_ratio_bound {eQ p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) :
    (992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525 <
    (525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (992 * 23 * b1 * b2 * b3 * b4) := by
  have hQ : sigmaPE 23 eQ * 22 < 23 ^ eQ * 23 :=
    sigmaPE_mul_sub_lt_of_le (b := 23) (by decide) le_rfl eQ
  have h1 : sigmaPE p1 a1 * (b1 - 1) < p1 ^ a1 * b1 := sigmaPE_mul_sub_lt_of_le hb1 hp1 a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 := sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 := sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have h4 : sigmaPE p4 a4 * (b4 - 1) < p4 ^ a4 * b4 := sigmaPE_mul_sub_lt_of_le hb4 hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hQ h1) h2) h3) h4
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 992 * 525)
  calc (992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525
      = (992 * 525) * (((((sigmaPE 23 eQ * 22) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (992 * 525) * (((((23 ^ eQ * 23) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hmul
    _ = (525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (992 * 23 * b1 * b2 * b3 * b4) := by ring

private lemma not_ab_of_tail_bounds {eQ p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4)
    (hconst : 992 * 23 * b1 * b2 * b3 * b4 ≤
      2 * (22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525)
    (hAb : 2 * (525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    False := by
  have hlt := tail_ratio_bound (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
    hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4
  set n := 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525) <
      (2 * n) * ((22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525) := by
    calc s * ((22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525)
        = s * (22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525 := by ring
      _ < n * (992 * 23 * b1 * b2 * b3 * b4) := hlt
      _ ≤ n * (2 * (22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((22 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 525) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_mul_71_lt_143n {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 197 ≤ p1) (hp2 : 199 ≤ p2) (hp3 : 211 ≤ p3) (hp4 : 223 ≤ p4) :
    71 * (992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      143 * (525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hlt := tail_ratio_bound (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
    (b1 := 197) (b2 := 199) (b3 := 211) (b4 := 223)
    (by decide) (by decide) (by decide) (by decide) hp1 hp2 hp3 hp4
  have hconst : 71 * (992 * 23 * 197 * 199 * 211 * 223) ≤
      143 * (22 * (197 - 1) * (199 - 1) * (211 - 1) * (223 - 1)) * 525 := by norm_num
  set n := 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : (71 * s) * ((22 * (197 - 1) * (199 - 1) * (211 - 1) * (223 - 1)) * 525) <
      (143 * n) * ((22 * (197 - 1) * (199 - 1) * (211 - 1) * (223 - 1)) * 525) := by
    calc (71 * s) * ((22 * (197 - 1) * (199 - 1) * (211 - 1) * (223 - 1)) * 525)
        = 71 * (s * (22 * (197 - 1) * (199 - 1) * (211 - 1) * (223 - 1)) * 525) := by ring
      _ < 71 * (n * (992 * 23 * 197 * 199 * 211 * 223)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (71 * (992 * 23 * 197 * 199 * 211 * 223)) := by ring
      _ ≤ n * (143 * (22 * (197 - 1) * (199 - 1) * (211 - 1) * (223 - 1)) * 525) := Nat.mul_le_mul_left _ hconst
      _ = (143 * n) * ((22 * (197 - 1) * (199 - 1) * (211 - 1) * (223 - 1)) * 525) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

-- Certified 73-triple small-P bound for eQ = 1 (P = p1*p2*p3 < 11,271,667)
private def checkSmallPTriple (p1 p2 p3 : ℕ) : Bool :=
  if p2 ≤ p1 || p3 ≤ p2 || 11271667 ≤ p1 * p2 * p3 then true
  else
    let d := 12075 * p1 * p2 * p3
    let s := 23808 * (p1 + 1) * (p2 + 1) * (p3 + 1)
    decide (2 * d < s) || decide (s * 100000 ≤ 2 * d * 99999)

private lemma smallP_ok :
    smallP1.all (fun p1 => smallP2.all (fun p2 => smallP3.all (fun p3 =>
      checkSmallPTriple p1 p2 p3))) = true := by decide +kernel

-- Certified pure-ℕ exclusion for Δ ∈ {2, 14}
private def exps3 : List ℕ := [1, 2, 3]

private def checkLeaf (Delta m3 s3 p3 : ℕ) : Bool :=
  if !(decide (s3 < 2 * m3)) || !(decide (2 * m3 * (p3 + 1) < s3 * (p3 + 2))) then true
  else
    let D := 2 * m3 - s3
    let q1 := (s3 - Delta) / D
    let ok1 := decide ((s3 - Delta) % D ≠ 0) || decide (q1 ≤ p3) || decide (LIMIT ≤ m3 * q1)
    let q := s3 / D + 1
    let ok2 := decide (LIMIT ≤ m3 * q * q) || decide (s3 * (q * q + q + 1) ≠ 2 * m3 * (q * q) + Delta)
    let ok3 := decide (LIMIT ≤ m3 * q * q * q) || decide (s3 * (q * q * q + q * q + q + 1) ≠ 2 * m3 * (q * q * q) + Delta)
    decide (Delta < s3) && ok1 && ok2 && ok3

private def badMod (Delta s : ℕ) : Bool :=
  decide (s % 3 = 0) || decide (s % 5 = 0) || decide (s % 23 = 0) ||
    (decide (Delta = 2) && decide (s % 7 = 0))

private def checkSmallDeltaE (Delta eQ : ℕ) : Bool :=
  let m0 := 525 * 23 ^ eQ
  let s0 := 992 * sigmaPE 23 eQ
  primesP1.all fun p1 =>
    exps3.all fun a1 =>
      let m1 := m0 * p1 ^ a1
      let s1 := s0 * sigmaPE p1 a1
      if decide (LIMIT ≤ m1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) || badMod Delta s1 then true
      else
        primesP2.all fun p2 =>
          if decide (p2 ≤ p1) || decide (s1 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * m1 * (p2 - 1) * (p2 + 1) * (p2 + 3)) then true
          else
            exps3.all fun a2 =>
              let m2 := m1 * p2 ^ a2
              let s2 := s1 * sigmaPE p2 a2
              if decide (LIMIT ≤ m2 * (p2 + 2) * (p2 + 4)) || badMod Delta s2 then true
              else
                primesP3.all fun p3 =>
                  if decide (p3 ≤ p2) || decide (s2 * p3 * (p3 + 2) ≤ 2 * m2 * (p3 - 1) * (p3 + 1)) then true
                  else
                    exps3.all fun a3 =>
                      let m3 := m2 * p3 ^ a3
                      let s3 := s2 * sigmaPE p3 a3
                      if decide (LIMIT ≤ m3 * (p3 + 2)) || badMod Delta s3 then true
                      else checkLeaf Delta m3 s3 p3

private lemma delta2_e4_ok : checkSmallDeltaE 2 4 = true := by decide +kernel
private lemma delta2_e6_ok : checkSmallDeltaE 2 6 = true := by decide +kernel
private lemma delta14_e2_ok : checkSmallDeltaE 14 2 = true := by decide +kernel
private lemma delta14_e4_ok : checkSmallDeltaE 14 4 = true := by decide +kernel
private lemma delta14_e6_ok : checkSmallDeltaE 14 6 = true := by decide +kernel

private lemma q_unique_of_bounds {s D q : ℕ} (hD : 0 < D) (hlo : s < D * q) (hhi : D * q < s + D) :
    q = s / D + 1 := by
  have hmod := Nat.div_add_mod s D
  have hrem := Nat.mod_lt s hD
  have h1 : D * (s / D) ≤ s := Nat.mul_div_le s D
  have hle1 : s / D + 1 ≤ q := by
    by_contra hlt
    have hq_le : q ≤ s / D := by omega
    have := Nat.mul_le_mul_left D hq_le
    omega
  have hle2 : q ≤ s / D + 1 := by
    by_contra hgt
    have hq_ge : s / D + 2 ≤ q := by omega
    have hmul := Nat.mul_le_mul_left D hq_ge
    have hD2 : D * (s / D + 2) = D * (s / D) + D + D := by ring
    rw [hD2] at hmul
    omega
  omega

private lemma leaf_no_sol {Delta m3 s3 p3 p4 a4 : ℕ}
    (hck : checkLeaf Delta m3 s3 p3 = true)
    (hs3_lt : s3 < 2 * m3)
    (hab3 : 2 * m3 * (p3 + 1) < s3 * (p3 + 2))
    (hp34 : p3 < p4)
    (ha4_lo : 1 ≤ a4) (ha4_hi : a4 ≤ 3)
    (hn_lt : m3 * p4 ^ a4 < LIMIT)
    (heq : s3 * sigmaPE p4 a4 = 2 * m3 * p4 ^ a4 + Delta) : False := by
  dsimp only [checkLeaf] at hck
  have hcond : (!(decide (s3 < 2 * m3)) || !(decide (2 * m3 * (p3 + 1) < s3 * (p3 + 2)))) = false := by
    rw [decide_eq_true hs3_lt, decide_eq_true hab3]; rfl
  rw [if_neg (by rw [hcond]; decide)] at hck
  set D := 2 * m3 - s3
  have hD_pos : 0 < D := by dsimp only [D]; omega
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hDlt, hok1⟩, hok2⟩, hok3⟩
  have hs3_gt : Delta < s3 := of_decide_eq_true hDlt
  have ha4_cases : a4 = 1 ∨ a4 = 2 ∨ a4 = 3 := by omega
  rcases ha4_cases with rfl | rfl | rfl
  · have hsig1 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hmul : D * p4 = s3 - Delta := by
      rw [hsig1, pow_one, mul_add, mul_one] at heq
      have hadd : D * p4 + s3 * p4 = 2 * m3 * p4 := by
        rw [← add_mul, show D + s3 = 2 * m3 by dsimp only [D]; omega]
      clear * - heq hadd hs3_gt; omega
    have hmod0 : (s3 - Delta) % D = 0 := by rw [← hmul, Nat.mul_mod_right]
    have hdiv_eq : (s3 - Delta) / D = p4 := by rw [← hmul, Nat.mul_div_cancel_left p4 hD_pos]
    rw [pow_one] at hn_lt
    rcases Bool.or_eq_true_iff.mp hok1 with h12 | hlim
    · rcases Bool.or_eq_true_iff.mp h12 with hmod | hle
      · exact (of_decide_eq_true hmod) hmod0
      · have := of_decide_eq_true hle; rw [hdiv_eq] at this; omega
    · have := of_decide_eq_true hlim; rw [hdiv_eq] at this; omega
  · have hsig2 : sigmaPE p4 2 = p4 * p4 + p4 + 1 := by simp [sigmaPE]; ring
    have hpow2 : p4 ^ 2 = p4 * p4 := by ring
    rw [hsig2, hpow2] at heq
    have hDp4 : D * (p4 * p4) = s3 * p4 + (s3 - Delta) := by
      rw [mul_add, mul_add, mul_one] at heq
      have hadd : D * (p4 * p4) + s3 * (p4 * p4) = 2 * m3 * (p4 * p4) := by
        rw [← add_mul, show D + s3 = 2 * m3 by dsimp only [D]; omega]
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
      have h2 : m3 * p4 * p4 = m3 * (p4 * p4) := by ring
      rw [h2] at h1; omega
    · have h1 := of_decide_eq_true hneq
      rw [← hp4_eq] at h1
      exact h1 (by simpa [mul_assoc] using heq)
  · have hsig3 : sigmaPE p4 3 = p4 * p4 * p4 + p4 * p4 + p4 + 1 := by simp [sigmaPE]; ring
    have hpow3 : p4 ^ 3 = p4 * p4 * p4 := by ring
    rw [hsig3, hpow3] at heq
    have hDp4 : D * (p4 * p4 * p4) = s3 * (p4 * p4) + s3 * p4 + (s3 - Delta) := by
      rw [mul_add, mul_add, mul_add, mul_one] at heq
      have hadd : D * (p4 * p4 * p4) + s3 * (p4 * p4 * p4) = 2 * m3 * (p4 * p4 * p4) := by
        rw [← add_mul, show D + s3 = 2 * m3 by dsimp only [D]; omega]
      clear * - heq hadd hs3_gt; omega
    have hgt_s : s3 < D * p4 := by
      have h1 : s3 * (p4 * p4) < (D * p4) * (p4 * p4) := by
        have : (D * p4) * (p4 * p4) = D * (p4 * p4 * p4) := by ring
        rw [this, hDp4]; clear * - hs3_gt; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlt_sD : D * p4 < s3 + D := by
      have hp4_pos : 1 ≤ p4 := by omega
      have hsub_lt : (p4 * p4 + p4 + 1) * (p4 - 1) < p4 * p4 * p4 := by
        have hmul : (p4 * p4 + p4 + 1) * (p4 - 1) + 1 = p4 * p4 * p4 := by
          have h1 : sigmaPE p4 2 * (p4 - 1) + 1 = p4 ^ 3 := sigmaPE_mul_sub_add_one hp4_pos 2
          have h2 : sigmaPE p4 2 = p4 * p4 + p4 + 1 := by simp [sigmaPE]; ring
          rw [h2, hpow3] at h1; exact h1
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
      have h2 : m3 * p4 * p4 * p4 = m3 * (p4 * p4 * p4) := by ring
      rw [h2] at h1; omega
    · have h1 := of_decide_eq_true hneq
      rw [← hp4_eq] at h1
      exact h1 (by simpa [mul_assoc] using heq)

/- ### Part 3: Verified merged interval-list subset-sum certifier for `sub47 p1` and greedy divisor bridge -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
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

private def properDivs12075 : List ℕ := [4025, 2415, 1725, 805, 575, 525, 483, 345, 175, 161, 115, 105, 75, 69, 35, 25, 23, 21, 15, 7, 5, 3, 1]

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

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- ### Part 5: Modular Exclusion (`Δ ∈ {2, 14}`), Symmetric Lifts (`Δ ≥ 18`), and Main Theorem `h3_proof` -/

private lemma small_delta_elim {Delta eQ a1 a2 a3 a4 p1 p2 p3 p4 n : ℕ}
    (hDelta : Delta = 2 ∨ Delta = 14)
    (heQ_lo : 1 ≤ eQ) (heQ_le6 : eQ ≤ 6)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3) (ha4_pos : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_197 : 197 ≤ p1) (hp2_199 : 199 ≤ p2) (hp3_211 : 211 ≤ p3) (hp4_223 : 223 ≤ p4)
    (hp1_lt : p1 < 321) (hp2_lt : p2 < 411) (hp3_lt : p3 < 891)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hD_eq : (∑ d ∈ n.divisors, d) - 2 * n = Delta)
    (hm3_def : 992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) : False := by
  have heq_sig : 992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Delta := by
    have h1 : ∑ d ∈ n.divisors, d = 2 * n + Delta := by omega
    rw [hsig_eq, hn_eq] at h1; exact h1
  set s0 := 992 * sigmaPE 23 eQ
  set s1 := s0 * sigmaPE p1 a1
  set s2 := s1 * sigmaPE p2 a2
  set s3 := s2 * sigmaPE p3 a3
  set s4 := s3 * sigmaPE p4 a4
  -- Divisibility obstructions on s4 = 2*n + Delta
  have hndvd3_s4 : s4 % 3 ≠ 0 := by
    have hn3 : 3 ∣ 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 525) _) _) _) _) _
    rcases hn3 with ⟨k, hk⟩
    have h1 : s4 = 2 * (3 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd5_s4 : s4 % 5 ≠ 0 := by
    have hn5 : 5 ∣ 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 5 ∣ 525) _) _) _) _) _
    rcases hn5 with ⟨k, hk⟩
    have h1 : s4 = 2 * (5 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd23_s4 : s4 % 23 ≠ 0 := by
    have h23d : 23 ∣ 23 ^ eQ := dvd_pow_self 23 (by omega)
    have hn23 : 23 ∣ 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h23d 525) _) _) _) _
    rcases hn23 with ⟨k, hk⟩
    have h1 : s4 = 2 * (23 * k) + Delta := by rw [← hk]; exact heq_sig
    rcases hDelta with rfl | rfl <;> omega
  have hndvd7_s4 : Delta = 2 → s4 % 7 ≠ 0 := by
    intro hD2
    have hn7 : 7 ∣ 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 7 ∣ 525) _) _) _) _) _
    rcases hn7 with ⟨k, hk⟩
    have h1 : s4 = 2 * (7 * k) + Delta := by rw [← hk]; exact heq_sig
    omega
  have hbad_of_dvd : ∀ s : ℕ, s ∣ s4 → badMod Delta s = false := by
    intro s hs
    have hnd : ∀ d : ℕ, s4 % d ≠ 0 → s % d ≠ 0 := fun d hd h0 =>
      hd (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hs))
    have h3 := hnd 3 hndvd3_s4
    have h5 := hnd 5 hndvd5_s4
    have h23 := hnd 23 hndvd23_s4
    dsimp only [badMod]
    rw [decide_eq_false h3, decide_eq_false h5, decide_eq_false h23]
    rcases hDelta with rfl | rfl
    · rw [decide_eq_true rfl, decide_eq_false (hnd 7 (hndvd7_s4 rfl))]; rfl
    · simp
  have hs3_dvd : s3 ∣ s4 := dvd_mul_right s3 _
  have hs2_dvd : s2 ∣ s4 := dvd_trans (dvd_mul_right s2 _) hs3_dvd
  have hs1_dvd : s1 ∣ s4 := dvd_trans (dvd_mul_right s1 _) hs2_dvd
  have hs0_dvd : s0 ∣ s4 := dvd_trans (dvd_mul_right s0 _) hs1_dvd
  have hbad0 : badMod Delta s0 = false := hbad_of_dvd s0 hs0_dvd
  have hbad1 : badMod Delta s1 = false := hbad_of_dvd s1 hs1_dvd
  have hbad2 : badMod Delta s2 = false := hbad_of_dvd s2 hs2_dvd
  have hbad3 : badMod Delta s3 = false := hbad_of_dvd s3 hs3_dvd
  -- Restrict eQ ∈ {4, 6} (Delta=2) or {2, 4, 6} (Delta=14)
  have heQ_ge2 : 2 ≤ eQ := by
    by_contra hlt
    have he1 : eQ = 1 := by omega
    subst he1
    have h0 : s0 % 3 = 0 := by decide
    dsimp only [badMod] at hbad0
    rw [decide_eq_true h0] at hbad0; cases hbad0
  have heQ_valid : (Delta = 2 ∧ (eQ = 4 ∨ eQ = 6)) ∨ (Delta = 14 ∧ (eQ = 2 ∨ eQ = 4 ∨ eQ = 6)) := by
    have hcases : eQ = 2 ∨ eQ = 3 ∨ eQ = 4 ∨ eQ = 5 ∨ eQ = 6 := by omega
    rcases hDelta with rfl | rfl
    · rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exfalso; dsimp only [s0, badMod] at hbad0; revert hbad0; decide
      · exfalso; dsimp only [s0, badMod] at hbad0; revert hbad0; decide
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exfalso; dsimp only [s0, badMod] at hbad0; revert hbad0; decide
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exfalso; dsimp only [s0, badMod] at hbad0; revert hbad0; decide
      · exact Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩
      · exfalso; dsimp only [s0, badMod] at hbad0; revert hbad0; decide
      · exact Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩
  -- At eQ ≥ 2, n < 10^21 forces a1, a2, a3, a4 ≤ 3
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have hQ2_le : 23 ^ 2 ≤ 23 ^ eQ := Nat.pow_le_pow_right (by decide) heQ_ge2
  have ha1_le3 : a1 ≤ 3 := by
    by_contra hgt
    have ha : 197 ^ 4 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_197 4) (Nat.pow_le_pow_right hp1_p.pos (by omega))
    have h1 : 525 * 23 ^ 2 * 197 ^ 4 * 199 * 211 * 223 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le)
        ha) (le_trans hp2_199 hp2_le_pow)) (le_trans hp3_211 hp3_le_pow)) (le_trans hp4_223 hp4_le_pow)
    have h2 : LIMIT ≤ 525 * 23 ^ 2 * 197 ^ 4 * 199 * 211 * 223 := by norm_num [LIMIT]
    clear * - h1 h2 hn_lt; omega
  have ha2_le3 : a2 ≤ 3 := by
    by_contra hgt
    have ha : 199 ^ 4 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left hp2_199 4) (Nat.pow_le_pow_right hp2_p.pos (by omega))
    have h1 : 525 * 23 ^ 2 * 197 * 199 ^ 4 * 211 * 223 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le)
        (le_trans hp1_197 hp1_le_pow)) ha) (le_trans hp3_211 hp3_le_pow)) (le_trans hp4_223 hp4_le_pow)
    have h2 : LIMIT ≤ 525 * 23 ^ 2 * 197 * 199 ^ 4 * 211 * 223 := by norm_num [LIMIT]
    clear * - h1 h2 hn_lt; omega
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt
    have ha : 211 ^ 4 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left hp3_211 4) (Nat.pow_le_pow_right hp3_p.pos (by omega))
    have h1 : 525 * 23 ^ 2 * 197 * 199 * 211 ^ 4 * 223 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le)
        (le_trans hp1_197 hp1_le_pow)) (le_trans hp2_199 hp2_le_pow)) ha) (le_trans hp4_223 hp4_le_pow)
    have h2 : LIMIT ≤ 525 * 23 ^ 2 * 197 * 199 * 211 ^ 4 * 223 := by norm_num [LIMIT]
    clear * - h1 h2 hn_lt; omega
  have ha4_le3 : a4 ≤ 3 := by
    by_contra hgt
    have ha : 223 ^ 4 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_left hp4_223 4) (Nat.pow_le_pow_right hp4_p.pos (by omega))
    have h1 : 525 * 23 ^ 2 * 197 * 199 * 211 * 223 ^ 4 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le)
        (le_trans hp1_197 hp1_le_pow)) (le_trans hp2_199 hp2_le_pow)) (le_trans hp3_211 hp3_le_pow)) ha
    have h2 : LIMIT ≤ 525 * 23 ^ 2 * 197 * 199 * 211 * 223 ^ 4 := by norm_num [LIMIT]
    clear * - h1 h2 hn_lt; omega
  have ha1_mem : a1 ∈ exps3 := by
    have : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by clear * - ha1_pos ha1_le3; omega
    rcases this with rfl | rfl | rfl <;> decide
  have ha2_mem : a2 ∈ exps3 := by
    have : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by clear * - ha2_pos ha2_le3; omega
    rcases this with rfl | rfl | rfl <;> decide
  have ha3_mem : a3 ∈ exps3 := by
    have : a3 = 1 ∨ a3 = 2 ∨ a3 = 3 := by clear * - ha3_pos ha3_le3; omega
    rcases this with rfl | rfl | rfl <;> decide
  have hckE : checkSmallDeltaE Delta eQ = true := by
    rcases heQ_valid with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · exact delta2_e4_ok
    · exact delta2_e6_ok
    · exact delta14_e2_ok
    · exact delta14_e4_ok
    · exact delta14_e6_ok
  set m0 := 525 * 23 ^ eQ
  set m1 := m0 * p1 ^ a1
  set m2 := m1 * p2 ^ a2
  set m3 := m2 * p3 ^ a3
  -- Prove the intermediate size and abundance pruning inequalities
  have hlim1 : m1 * (p1 + 2) * (p1 + 4) * (p1 + 6) < LIMIT := by
    have hle : m1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (le_trans hp12 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    clear * - hle hn_lt; omega
  have hlim2 : m2 * (p2 + 2) * (p2 + 4) < LIMIT := by
    have hle : m2 * (p2 + 2) * (p2 + 4) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (le_trans hp23 hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    clear * - hle hn_lt; omega
  have hlim3 : m3 * (p3 + 2) < LIMIT := by
    have hle : m3 * (p3 + 2) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul le_rfl (le_trans hp34 hp4_le_pow)
    clear * - hle hn_lt; omega
  have hAb_s4 : 2 * (m3 * p4 ^ a4) < s4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hab1 : 2 * m1 * (p2 - 1) * (p2 + 1) * (p2 + 3) < s1 * p2 * (p2 + 2) * (p2 + 4) := by
    have h2 := sigmaPE_mul_sub_lt_of_le (b := p2) (by omega) le_rfl a2
    have h3 := sigmaPE_mul_sub_lt_of_le (b := p2 + 2) (by omega) hp23 a3
    have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := p2 + 4) (by omega) (by omega) a4
    have hprod := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4
    have hs1_pos : 0 < s1 := by
      dsimp only [s1, s0]
      have := sigmaPE_pos 23 eQ; have := sigmaPE_pos p1 a1; positivity
    have hmul := Nat.mul_lt_mul_of_pos_left hprod hs1_pos
    have h1 : (2 * m1 * (p2 - 1) * (p2 + 1) * (p2 + 3)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        (s1 * p2 * (p2 + 2) * (p2 + 4)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      calc (2 * m1 * (p2 - 1) * (p2 + 1) * (p2 + 3)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
          = (2 * (m3 * p4 ^ a4)) * ((p2 - 1) * (p2 + 1) * (p2 + 3)) := by dsimp only [m3, m2]; ring
        _ < s4 * ((p2 - 1) * (p2 + 1) * (p2 + 3)) :=
            Nat.mul_lt_mul_of_pos_right hAb_s4 (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        _ = s1 * (((sigmaPE p2 a2 * (p2 - 1)) * (sigmaPE p3 a3 * (p2 + 2 - 1))) *
            (sigmaPE p4 a4 * (p2 + 4 - 1))) := by
              rw [show p2 + 2 - 1 = p2 + 1 by omega, show p2 + 4 - 1 = p2 + 3 by omega]
              dsimp only [s4, s3, s2]; ring
        _ < s1 * (((p2 ^ a2 * p2) * (p3 ^ a3 * (p2 + 2))) * (p4 ^ a4 * (p2 + 4))) := hmul
        _ = (s1 * p2 * (p2 + 2) * (p2 + 4)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hab2 : 2 * m2 * (p3 - 1) * (p3 + 1) < s2 * p3 * (p3 + 2) := by
    have h3 := sigmaPE_mul_sub_lt_of_le (b := p3) (by omega) le_rfl a3
    have h4 := sigmaPE_mul_sub_lt_of_le (b := p3 + 2) (by omega) hp34 a4
    have hprod := Nat.mul_lt_mul_of_lt_of_lt h3 h4
    have hs2_pos : 0 < s2 := by
      dsimp only [s2, s1, s0]
      have := sigmaPE_pos 23 eQ; have := sigmaPE_pos p1 a1; have := sigmaPE_pos p2 a2; positivity
    have hmul := Nat.mul_lt_mul_of_pos_left hprod hs2_pos
    have h1 : (2 * m2 * (p3 - 1) * (p3 + 1)) * (p3 ^ a3 * p4 ^ a4) <
        (s2 * p3 * (p3 + 2)) * (p3 ^ a3 * p4 ^ a4) := by
      calc (2 * m2 * (p3 - 1) * (p3 + 1)) * (p3 ^ a3 * p4 ^ a4)
          = (2 * (m3 * p4 ^ a4)) * ((p3 - 1) * (p3 + 1)) := by dsimp only [m3]; ring
        _ < s4 * ((p3 - 1) * (p3 + 1)) :=
            Nat.mul_lt_mul_of_pos_right hAb_s4 (Nat.mul_pos (by omega) (by omega))
        _ = s2 * ((sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p3 + 2 - 1))) := by
              rw [show p3 + 2 - 1 = p3 + 1 by omega]
              dsimp only [s4, s3]; ring
        _ < s2 * ((p3 ^ a3 * p3) * (p4 ^ a4 * (p3 + 2))) := hmul
        _ = (s2 * p3 * (p3 + 2)) * (p3 ^ a3 * p4 ^ a4) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hab3 : 2 * m3 * (p3 + 1) < s3 * (p3 + 2) := by
    have h4 := sigmaPE_mul_sub_lt_of_le (b := p3 + 2) (by omega) hp34 a4
    have hs3_pos : 0 < s3 := by
      dsimp only [s3, s2, s1, s0]
      have := sigmaPE_pos 23 eQ; have := sigmaPE_pos p1 a1; have := sigmaPE_pos p2 a2
      have := sigmaPE_pos p3 a3; positivity
    have hmul := Nat.mul_lt_mul_of_pos_left h4 hs3_pos
    have h1 : (2 * m3 * (p3 + 1)) * p4 ^ a4 < (s3 * (p3 + 2)) * p4 ^ a4 := by
      calc (2 * m3 * (p3 + 1)) * p4 ^ a4
          = (2 * (m3 * p4 ^ a4)) * (p3 + 1) := by ring
        _ < s4 * (p3 + 1) := Nat.mul_lt_mul_of_pos_right hAb_s4 (by omega)
        _ = s3 * (sigmaPE p4 a4 * (p3 + 2 - 1)) := by
              rw [show p3 + 2 - 1 = p3 + 1 by omega]
              dsimp only [s4]; ring
        _ < s3 * (p4 ^ a4 * (p3 + 2)) := hmul
        _ = (s3 * (p3 + 2)) * p4 ^ a4 := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Unpack checkSmallDeltaE at (p1, a1, p2, a2, p3, a3)
  dsimp only [checkSmallDeltaE] at hckE
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hckE p1 (mem_primesP1 hp1_p hp1_197 hp1_lt)) a1 ha1_mem
  have hc1 : (decide (LIMIT ≤ m1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) || badMod Delta s1) = false := by
    rw [decide_eq_false (by clear * - hlim1; omega), hbad1]; rfl
  rw [if_neg (by rw [hc1]; decide)] at h1
  have h2 := List.all_eq_true.mp h1 p2 (mem_primesP2 hp2_p hp2_199 hp2_lt)
  have hc2 : (decide (p2 ≤ p1) || decide (s1 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * m1 * (p2 - 1) * (p2 + 1) * (p2 + 3))) = false := by
    rw [decide_eq_false (by clear * - hp12; omega), decide_eq_false (by clear * - hab1; omega)]; rfl
  rw [if_neg (by rw [hc2]; decide)] at h2
  have h3 := List.all_eq_true.mp h2 a2 ha2_mem
  have hc3 : (decide (LIMIT ≤ m2 * (p2 + 2) * (p2 + 4)) || badMod Delta s2) = false := by
    rw [decide_eq_false (by clear * - hlim2; omega), hbad2]; rfl
  rw [if_neg (by rw [hc3]; decide)] at h3
  have h4 := List.all_eq_true.mp h3 p3 (mem_primesP3 hp3_p hp3_211 hp3_lt)
  have hc4 : (decide (p3 ≤ p2) || decide (s2 * p3 * (p3 + 2) ≤ 2 * m2 * (p3 - 1) * (p3 + 1))) = false := by
    rw [decide_eq_false (by clear * - hp23; omega), decide_eq_false (by clear * - hab2; omega)]; rfl
  rw [if_neg (by rw [hc4]; decide)] at h4
  have h5 := List.all_eq_true.mp h4 a3 ha3_mem
  have hc5 : (decide (LIMIT ≤ m3 * (p3 + 2)) || badMod Delta s3) = false := by
    rw [decide_eq_false (by clear * - hlim3; omega), hbad3]; rfl
  rw [if_neg (by rw [hc5]; decide)] at h5
  have hn_lt' : m3 * p4 ^ a4 < LIMIT := by rw [← hn_eq]; exact hn_lt
  exact leaf_no_sol h5 hm3_def hab3 (by clear * - hp34; omega) ha4_pos ha4_le3 hn_lt'
    (by dsimp only [s4] at heq_sig; rw [heq_sig]; ring)

private lemma big_delta_cov_eQ_ge2 {eQ a1 a2 a3 a4 p1 p2 p3 p4 n Δ : ℕ}
    (heQ_ge2 : 2 ≤ eQ)
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3) (ha4_pos : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_197 : 197 ≤ p1) (hp2_199 : 199 ≤ p2) (hp3_211 : 211 ≤ p3) (hp4_223 : 223 ≤ p4)
    (hp1_lt : p1 < 321) (hp2_lt : p2 < 411) (hp3_lt : p3 < 891)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT)
    (h71_Del : 71 * Δ < n) (hDel_big : 18 ≤ Δ) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have hQ2_le : 23 ^ 2 ≤ 23 ^ eQ := Nat.pow_le_pow_right (by decide) heQ_ge2
  have hp4_lt : p4 < 435294588 := by
    by_contra hge
    have h1 : 525 * 23 ^ 2 * 197 * 199 * 211 * 435294588 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hQ2_le)
        (le_trans hp1_197 hp1_le_pow)) (le_trans hp2_199 hp2_le_pow))
        (le_trans hp3_211 hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    have h2 : LIMIT ≤ 525 * 23 ^ 2 * 197 * 199 * 211 * 435294588 := by norm_num [LIMIT]
    clear * - h1 h2 hn_lt; omega
  obtain ⟨hA0_div, hA0_sum, hA0_cov_raw⟩ := seed525_cov
  set A0 : Finset ℕ := properDivs525.toFinset
  have hA0_cov : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A0, d) - 18 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hA0_cov_raw t ht1 (by clear * - ht2; omega)
  have hndvd_525 : ∀ q : ℕ, q.Prime → 23 ≤ q → ¬ q ∣ 525 := by
    intro q hq hq23 hd
    have h1 : q ∣ 3 * 5 * 5 * 7 := hd
    rcases hq.dvd_mul.mp h1 with h2 | h7
    · rcases hq.dvd_mul.mp h2 with h3 | h5
      · rcases hq.dvd_mul.mp h3 with h3' | h5'
        · have := Nat.le_of_dvd (by decide) h3'; omega
        · have := Nat.le_of_dvd (by decide) h5'; omega
      · have := Nat.le_of_dvd (by decide) h5; omega
    · have := Nat.le_of_dvd (by decide) h7; omega
  have hndvd_A0_23 : ∀ d ∈ A0, ¬ 23 ∣ d := fun d hd h =>
    hndvd_525 23 prime_23 le_rfl (dvd_trans h (hA0_div d hd).1)
  have hstepQ : 2 * 18 + 23 * 18 ≤ (∑ d ∈ A0, d) + 1 := by rw [hA0_sum]; decide
  obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by decide) hndvd_A0_23 hstepQ hA0_cov eQ
  have hsigQ_ge : 553 ≤ sigmaPE 23 eQ := sigmaPE_23_ge_553 heQ_ge2
  have hSA1_ge : 467 * 553 ≤ ∑ d ∈ A1, d := by
    rw [hA1_sum, hA0_sum]; exact Nat.mul_le_mul_left 467 hsigQ_ge
  have hndvd_A1_p1 : ∀ d ∈ A1, ¬ p1 ∣ d := by
    intro d hd hdiv
    obtain ⟨b, hb, k, _, rfl⟩ := hA1_el d hd
    rcases hp1_p.dvd_mul.mp hdiv with h1 | h2
    · exact hndvd_525 p1 hp1_p (by omega) (dvd_trans h1 (hA0_div b hb).1)
    · have := (Nat.prime_dvd_prime_iff_eq hp1_p prime_23).mp (hp1_p.dvd_of_dvd_pow h2); omega
  have hA1_cov' : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A1, d) - 18 → ∃ T ⊆ A1, ∑ d ∈ T, d = t := by
    intro t ht1 ht2; rw [hA1_sum] at ht2; exact hA1_cov t ht1 ht2
  obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by clear * - hp1_197; omega) hndvd_A1_p1
      (by clear * - hp1_lt hSA1_ge; omega) hA1_cov' a1
  have hSA2_ge : 467 * 553 * 198 ≤ ∑ d ∈ A2, d := by
    rw [hA2_sum]
    exact Nat.mul_le_mul hSA1_ge (le_trans (by clear * - hp1_197; omega) (sigmaPE_ge_add_one ha1_pos))
  have hndvd_A2_p2 : ∀ d ∈ A2, ¬ p2 ∣ d := by
    intro d hd hdiv
    obtain ⟨b, hb, k, _, rfl⟩ := hA2_el d hd
    rcases hp2_p.dvd_mul.mp hdiv with h1 | h2
    · obtain ⟨b0, hb0, k0, _, rfl⟩ := hA1_el b hb
      rcases hp2_p.dvd_mul.mp h1 with h11 | h12
      · exact hndvd_525 p2 hp2_p (by omega) (dvd_trans h11 (hA0_div b0 hb0).1)
      · have := (Nat.prime_dvd_prime_iff_eq hp2_p prime_23).mp (hp2_p.dvd_of_dvd_pow h12); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow h2); omega
  have hA2_cov' : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A2, d) - 18 → ∃ T ⊆ A2, ∑ d ∈ T, d = t := by
    intro t ht1 ht2; rw [hA2_sum] at ht2; exact hA2_cov t ht1 ht2
  obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by clear * - hp2_199; omega) hndvd_A2_p2
      (by clear * - hp2_lt hSA2_ge; omega) hA2_cov' a2
  have hSA3_ge : 467 * 553 * 198 * 200 ≤ ∑ d ∈ A3, d := by
    rw [hA3_sum]
    exact Nat.mul_le_mul hSA2_ge (le_trans (by clear * - hp2_199; omega) (sigmaPE_ge_add_one ha2_pos))
  have hndvd_A3_p3 : ∀ d ∈ A3, ¬ p3 ∣ d := by
    intro d hd hdiv
    obtain ⟨b, hb, k, _, rfl⟩ := hA3_el d hd
    rcases hp3_p.dvd_mul.mp hdiv with h1 | h2
    · obtain ⟨b1, hb1, k1, _, rfl⟩ := hA2_el b hb
      rcases hp3_p.dvd_mul.mp h1 with h11 | h12
      · obtain ⟨b0, hb0, k0, _, rfl⟩ := hA1_el b1 hb1
        rcases hp3_p.dvd_mul.mp h11 with h111 | h112
        · exact hndvd_525 p3 hp3_p (by omega) (dvd_trans h111 (hA0_div b0 hb0).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p prime_23).mp (hp3_p.dvd_of_dvd_pow h112); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow h12); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow h2); omega
  have hA3_cov' : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A3, d) - 18 → ∃ T ⊆ A3, ∑ d ∈ T, d = t := by
    intro t ht1 ht2; rw [hA3_sum] at ht2; exact hA3_cov t ht1 ht2
  obtain ⟨A4, hA4_el, hA4_sum, hA4_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by clear * - hp3_211; omega) hndvd_A3_p3
      (by clear * - hp3_lt hSA3_ge; omega) hA3_cov' a3
  have hSA4_ge : 467 * 553 * 198 * 200 * 212 ≤ ∑ d ∈ A4, d := by
    rw [hA4_sum]
    exact Nat.mul_le_mul hSA3_ge (le_trans (by clear * - hp3_211; omega) (sigmaPE_ge_add_one ha3_pos))
  have hndvd_A4_p4 : ∀ d ∈ A4, ¬ p4 ∣ d := by
    intro d hd hdiv
    obtain ⟨b, hb, k, _, rfl⟩ := hA4_el d hd
    rcases hp4_p.dvd_mul.mp hdiv with h1 | h2
    · obtain ⟨b2, hb2, k2, _, rfl⟩ := hA3_el b hb
      rcases hp4_p.dvd_mul.mp h1 with h11 | h12
      · obtain ⟨b1, hb1, k1, _, rfl⟩ := hA2_el b2 hb2
        rcases hp4_p.dvd_mul.mp h11 with h111 | h112
        · obtain ⟨b0, hb0, k0, _, rfl⟩ := hA1_el b1 hb1
          rcases hp4_p.dvd_mul.mp h111 with h1111 | h1112
          · exact hndvd_525 p4 hp4_p (by omega) (dvd_trans h1111 (hA0_div b0 hb0).1)
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p prime_23).mp (hp4_p.dvd_of_dvd_pow h1112); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp (hp4_p.dvd_of_dvd_pow h112); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow h12); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow h2); omega
  have hA4_cov' : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A4, d) - 18 → ∃ T ⊆ A4, ∑ d ∈ T, d = t := by
    intro t ht1 ht2; rw [hA4_sum] at ht2; exact hA4_cov t ht1 ht2
  obtain ⟨A5, hA5_el, hA5_sum, hA5_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by clear * - hp4_223; omega) hndvd_A4_p4
      (by clear * - hp4_lt hSA4_ge; omega) hA4_cov' a4
  have hA5_sub_n : A5 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨a4x, ha4x, k4, hk4, rfl⟩ := hA5_el d hd
    obtain ⟨a3x, ha3x, k3, hk3, rfl⟩ := hA4_el a4x ha4x
    obtain ⟨a2x, ha2x, k2, hk2, rfl⟩ := hA3_el a3x ha3x
    obtain ⟨a1x, ha1x, k1, hk1, rfl⟩ := hA2_el a2x ha2x
    obtain ⟨b0, hb0, k0, hk0, rfl⟩ := hA1_el a1x ha1x
    obtain ⟨hb0_dvd, hb0_lt⟩ := hA0_div b0 hb0
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hb0_dvd
        (Nat.pow_dvd_pow 23 hk0)) (Nat.pow_dvd_pow p1 hk1)) (Nat.pow_dvd_pow p2 hk2))
        (Nat.pow_dvd_pow p3 hk3)) (Nat.pow_dvd_pow p4 hk4)
    · rw [hn_eq]
      have h0 : b0 * 23 ^ k0 < 525 * 23 ^ eQ :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb0_lt (pow_pos (by decide : 0 < 23) k0))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk0))
      have h1 : b0 * 23 ^ k0 * p1 ^ k1 < 525 * 23 ^ eQ * p1 ^ a1 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h0 (pow_pos hp1_p.pos k1))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1_p.pos hk1))
      have h2 : b0 * 23 ^ k0 * p1 ^ k1 * p2 ^ k2 < 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp2_p.pos k2))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hk2))
      have h3 : b0 * 23 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ k3 < 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp3_p.pos k3))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk3))
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 (pow_pos hp4_p.pos k4))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hk4))
  have hS5_ge : 467 * 553 * 198 * 200 * 212 * 224 ≤ ∑ d ∈ A5, d := by
    rw [hA5_sum]
    exact Nat.mul_le_mul hSA4_ge (le_trans (by clear * - hp4_223; omega) (sigmaPE_ge_add_one ha4_pos))
  have hn_le_S5 : n ≤ 2 * (∑ d ∈ A5, d) := by
    rw [hn_eq, hA5_sum, hA4_sum, hA3_sum, hA2_sum, hA1_sum, hA0_sum]
    have h1 : 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤
        (2 * 467) * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide)
        (sigmaPE_ge_pow 23 eQ)) (sigmaPE_ge_pow p1 a1)) (sigmaPE_ge_pow p2 a2))
        (sigmaPE_ge_pow p3 a3)) (sigmaPE_ge_pow p4 a4)
    have h2 : (2 * 467) * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
        2 * (467 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
    rwa [h2] at h1
  have hDel_hi : Δ ≤ (∑ d ∈ A4, d) * sigmaPE p4 a4 - 18 := by
    rw [← hA5_sum]; clear * - h71_Del hn_le_S5 hS5_ge; omega
  obtain ⟨T, hT, hs⟩ := hA5_cov Δ hDel_big hDel_hi
  exact ⟨T, Finset.Subset.trans hT hA5_sub_n, hs⟩

private lemma big_delta_cov_eQ_eq1 {a1 a2 a3 a4 p1 p2 p3 p4 n Δ : ℕ}
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3) (ha4_pos : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_197 : 197 ≤ p1) (hp2_199 : 199 ≤ p2) (hp3_211 : 211 ≤ p3) (hp4_223 : 223 ≤ p4)
    (hp1_lt : p1 < 321) (hp2_lt : p2 < 411) (hp3_lt : p3 < 891)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT)
    (hAb_raw : 2 * (12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      23808 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hm3_def : 23808 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (h71_Del : 71 * Δ < n) (hDel_big : 18 ≤ Δ) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
  obtain ⟨hC0_div, hC0_sum, hC0_cov_raw⟩ := seed12075_cov
  set C0 : Finset ℕ := properDivs12075.toFinset
  have hC0_cov : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ C0, d) - 18 → ∃ T ⊆ C0, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    rw [hC0_sum] at ht2
    exact hC0_cov_raw t ht1 (by clear * - ht2; omega)
  have hndvd_12075 : ∀ q : ℕ, q.Prime → 197 ≤ q → ¬ q ∣ 12075 := by
    intro q hq hq197 hd
    have h1 : q ∣ 3 * 5 * 5 * 7 * 23 := hd
    rcases hq.dvd_mul.mp h1 with h2 | h23
    · rcases hq.dvd_mul.mp h2 with h3 | h7
      · rcases hq.dvd_mul.mp h3 with h4 | h5
        · rcases hq.dvd_mul.mp h4 with h3' | h5'
          · have := Nat.le_of_dvd (by decide) h3'; omega
          · have := Nat.le_of_dvd (by decide) h5'; omega
        · have := Nat.le_of_dvd (by decide) h5; omega
      · have := Nat.le_of_dvd (by decide) h7; omega
    · have := Nat.le_of_dvd (by decide) h23; omega
  have hndvd_C0_p1 : ∀ d ∈ C0, ¬ p1 ∣ d := fun d hd h =>
    hndvd_12075 p1 hp1_p hp1_197 (dvd_trans h (hC0_div d hd).1)
  obtain ⟨C1, hC1_el, hC1_sum, hC1_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by clear * - hp1_197; omega) hndvd_C0_p1
      (by rw [hC0_sum]; clear * - hp1_lt; omega) hC0_cov a1
  have hSC1_ge : 11733 * 198 ≤ ∑ d ∈ C1, d := by
    rw [hC1_sum, hC0_sum]
    exact Nat.mul_le_mul_left 11733 (le_trans (by clear * - hp1_197; omega) (sigmaPE_ge_add_one ha1_pos))
  have hndvd_C1_p2 : ∀ d ∈ C1, ¬ p2 ∣ d := by
    intro d hd hdiv
    obtain ⟨b, hb, k, _, rfl⟩ := hC1_el d hd
    rcases hp2_p.dvd_mul.mp hdiv with h1 | h2
    · exact hndvd_12075 p2 hp2_p (by omega) (dvd_trans h1 (hC0_div b hb).1)
    · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow h2); omega
  have hC1_cov' : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ C1, d) - 18 → ∃ T ⊆ C1, ∑ d ∈ T, d = t := by
    intro t ht1 ht2; rw [hC1_sum] at ht2; exact hC1_cov t ht1 ht2
  obtain ⟨C2, hC2_el, hC2_sum, hC2_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by clear * - hp2_199; omega) hndvd_C1_p2
      (by clear * - hp2_lt hSC1_ge; omega) hC1_cov' a2
  have hSC2_ge : 11733 * 198 * 200 ≤ ∑ d ∈ C2, d := by
    rw [hC2_sum]
    exact Nat.mul_le_mul hSC1_ge (le_trans (by clear * - hp2_199; omega) (sigmaPE_ge_add_one ha2_pos))
  have hndvd_C2_p3 : ∀ d ∈ C2, ¬ p3 ∣ d := by
    intro d hd hdiv
    obtain ⟨b, hb, k, _, rfl⟩ := hC2_el d hd
    rcases hp3_p.dvd_mul.mp hdiv with h1 | h2
    · obtain ⟨b0, hb0, k0, _, rfl⟩ := hC1_el b hb
      rcases hp3_p.dvd_mul.mp h1 with h11 | h12
      · exact hndvd_12075 p3 hp3_p (by omega) (dvd_trans h11 (hC0_div b0 hb0).1)
      · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow h12); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow h2); omega
  have hC2_cov' : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ C2, d) - 18 → ∃ T ⊆ C2, ∑ d ∈ T, d = t := by
    intro t ht1 ht2; rw [hC2_sum] at ht2; exact hC2_cov t ht1 ht2
  obtain ⟨C3, hC3_el, hC3_sum, hC3_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by clear * - hp3_211; omega) hndvd_C2_p3
      (by clear * - hp3_lt hSC2_ge; omega) hC2_cov' a3
  have hSC3_ge : 11733 * 198 * 200 * 212 ≤ ∑ d ∈ C3, d := by
    rw [hC3_sum]
    exact Nat.mul_le_mul hSC2_ge (le_trans (by clear * - hp3_211; omega) (sigmaPE_ge_add_one ha3_pos))
  -- Prove 2 * 18 + p4 * 18 ≤ (∑ d ∈ C3, d) + 1 via P ≥ 11,271,667 vs 73-triple smallP_ok
  set P := p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hSC3_ge_P : 11733 * P ≤ ∑ d ∈ C3, d := by
    rw [hC3_sum, hC2_sum, hC1_sum, hC0_sum]
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 11733
      (sigmaPE_ge_pow p1 a1)) (sigmaPE_ge_pow p2 a2)) (sigmaPE_ge_pow p3 a3)
    have h2 : 11733 * P = 11733 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by dsimp only [P]; ring
    rw [h2]; exact h1
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have hstep4 : 2 * 18 + p4 * 18 ≤ (∑ d ∈ C3, d) + 1 := by
    by_cases hP_ge : 11271667 ≤ P
    · have h12075_P_pos : 0 < 12075 * P := by
        have : 0 < P := by clear * - hP_ge; omega
        positivity
      have hn_ge : 12075 * P * p4 < LIMIT := by
        have hle : 12075 * P * p4 ≤ n := by
          rw [hn_eq]
          have h1 : 12075 * P * p4 = 12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 := by dsimp only [P]; ring
          rw [h1]; exact Nat.mul_le_mul_left _ hp4_le_pow
        clear * - hle hn_lt; omega
      have hquad : 18 * LIMIT + 35 * (12075 * P) ≤ (12075 * P) * (11733 * P) := by
        have hbase : 18 * LIMIT ≤ 11271667 * (12075 * 11733 * 11271667 - 35 * 12075) := by norm_num [LIMIT]
        have hlin : 12075 * 11733 * 11271667 - 35 * 12075 ≤ 12075 * 11733 * P - 35 * 12075 := by
          clear * - hP_ge; omega
        have hmul := le_trans hbase (Nat.mul_le_mul hP_ge hlin)
        have hsub : 35 * 12075 ≤ 12075 * 11733 * P := by clear * - hP_ge; omega
        have heq : P * (12075 * 11733 * P - 35 * 12075) + 35 * (12075 * P) = (12075 * P) * (11733 * P) := by
          have : P * (12075 * 11733 * P - 35 * 12075) + P * (35 * 12075) = P * (12075 * 11733 * P) := by
            rw [← mul_add, Nat.sub_add_cancel hsub]
          have h3 : P * (35 * 12075) = 35 * (12075 * P) := by ring
          have h4 : P * (12075 * 11733 * P) = (12075 * P) * (11733 * P) := by ring
          rw [h3, h4] at this; exact this
        clear * - hmul heq; omega
      have hlt_mul : (12075 * P) * (18 * p4 + 35) < (12075 * P) * (11733 * P) := by
        calc (12075 * P) * (18 * p4 + 35)
            = 18 * (12075 * P * p4) + 35 * (12075 * P) := by ring
          _ < 18 * LIMIT + 35 * (12075 * P) := by clear * - hn_ge; omega
          _ ≤ (12075 * P) * (11733 * P) := hquad
      have h1 : 18 * p4 + 35 < 11733 * P := Nat.lt_of_mul_lt_mul_left hlt_mul
      clear * - h1 hSC3_ge_P; omega
    · -- P < 11,271,667 forces a1 = a2 = a3 = 1, p1 < 225, p2 < 239, p3 < 289
      have ha1_eq : a1 = 1 := by
        by_contra hne
        have h2 : 197 ^ 2 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_197 2) (Nat.pow_le_pow_right hp1_p.pos (by omega))
        have hge : 197 ^ 2 * 199 * 211 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul h2 (le_trans hp2_199 hp2_le_pow)) (le_trans hp3_211 hp3_le_pow)
        clear * - hge hP_ge; omega
      have ha2_eq : a2 = 1 := by
        by_contra hne
        have h2 : 199 ^ 2 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left hp2_199 2) (Nat.pow_le_pow_right hp2_p.pos (by omega))
        have hge : 197 * 199 ^ 2 * 211 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_197 hp1_le_pow) h2) (le_trans hp3_211 hp3_le_pow)
        clear * - hge hP_ge; omega
      have ha3_eq : a3 = 1 := by
        by_contra hne
        have h2 : 211 ^ 2 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left hp3_211 2) (Nat.pow_le_pow_right hp3_p.pos (by omega))
        have hge : 197 * 199 * 211 ^ 2 ≤ P :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_197 hp1_le_pow) (le_trans hp2_199 hp2_le_pow)) h2
        clear * - hge hP_ge; omega
      have hP_eq : P = p1 * p2 * p3 := by dsimp only [P]; rw [ha1_eq, ha2_eq, ha3_eq]; simp
      have hp1_225 : p1 < 225 := by
        by_contra hge
        have h1 : 225 * 227 * 229 ≤ P := by
          rw [hP_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        clear * - h1 hP_ge; omega
      have hp2_239 : p2 < 239 := by
        by_contra hge
        have h1 : 197 * 239 * 241 ≤ P := by
          rw [hP_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul hp1_197 (by omega)) (by omega)
        clear * - h1 hP_ge; omega
      have hp3_289 : p3 < 289 := by
        by_contra hge
        have h1 : 197 * 199 * 289 ≤ P := by
          rw [hP_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul hp1_197 hp2_199) (by omega)
        clear * - h1 hP_ge; omega
      have hckP := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp smallP_ok
        p1 (mem_smallP1 hp1_p hp1_197 hp1_225)) p2 (mem_smallP2 hp2_p hp2_199 hp2_239))
        p3 (mem_smallP3 hp3_p hp3_211 hp3_289)
      dsimp only [checkSmallPTriple] at hckP
      have hcond : (p2 ≤ p1 || p3 ≤ p2 || 11271667 ≤ p1 * p2 * p3) = false := by
        rw [decide_eq_false (by clear * - hp12; omega), decide_eq_false (by clear * - hp23; omega),
            decide_eq_false (by rw [← hP_eq]; exact hP_ge)]; rfl
      rw [if_neg (by rw [hcond]; decide)] at hckP
      have hsig1 : ∀ q : ℕ, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
      rcases Bool.or_eq_true_iff.mp hckP with hab_pre | hcap_p4
      · exfalso
        have h1 := of_decide_eq_true hab_pre
        rw [ha1_eq, ha2_eq, ha3_eq, hsig1, hsig1, hsig1, pow_one, pow_one, pow_one] at hm3_def
        clear * - h1 hm3_def; omega
      · have h1 := of_decide_eq_true hcap_p4
        have hp4_lt_100k : p4 < 100000 := by
          by_contra hge
          have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := 100000) (by norm_num) (by clear * - hge; omega) a4
          have hsub : (100000 : ℕ) - 1 = 99999 := by norm_num
          rw [hsub] at h4
          set dpre := 12075 * p1 * p2 * p3
          set spre := 23808 * (p1 + 1) * (p2 + 1) * (p3 + 1)
          have hAb' : 2 * (dpre * p4 ^ a4) < spre * sigmaPE p4 a4 := by
            rw [ha1_eq, ha2_eq, ha3_eq, hsig1, hsig1, hsig1, pow_one, pow_one, pow_one] at hAb_raw
            exact hAb_raw
          have hmul : (2 * (dpre * p4 ^ a4)) * 99999 < (2 * (dpre * p4 ^ a4)) * 99999 := by
            calc (2 * (dpre * p4 ^ a4)) * 99999
                < (spre * sigmaPE p4 a4) * 99999 := Nat.mul_lt_mul_of_pos_right hAb' (by norm_num)
              _ = spre * (sigmaPE p4 a4 * 99999) := by ring
              _ < spre * (p4 ^ a4 * 100000) := Nat.mul_lt_mul_of_pos_left h4 (by dsimp only [spre]; positivity)
              _ = (spre * 100000) * p4 ^ a4 := by ring
              _ ≤ (2 * dpre * 99999) * p4 ^ a4 := Nat.mul_le_mul_right _ h1
              _ = (2 * (dpre * p4 ^ a4)) * 99999 := by ring
          exact lt_irrefl _ hmul
        clear * - hp4_lt_100k hSC3_ge; omega
  have hndvd_C3_p4 : ∀ d ∈ C3, ¬ p4 ∣ d := by
    intro d hd hdiv
    obtain ⟨b, hb, k, _, rfl⟩ := hC3_el d hd
    rcases hp4_p.dvd_mul.mp hdiv with h1 | h2
    · obtain ⟨b1, hb1, k1, _, rfl⟩ := hC2_el b hb
      rcases hp4_p.dvd_mul.mp h1 with h11 | h12
      · obtain ⟨b0, hb0, k0, _, rfl⟩ := hC1_el b1 hb1
        rcases hp4_p.dvd_mul.mp h11 with h111 | h112
        · exact hndvd_12075 p4 hp4_p (by omega) (dvd_trans h111 (hC0_div b0 hb0).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp (hp4_p.dvd_of_dvd_pow h112); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow h12); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow h2); omega
  have hC3_cov' : ∀ t, 18 ≤ t → t ≤ (∑ d ∈ C3, d) - 18 → ∃ T ⊆ C3, ∑ d ∈ T, d = t := by
    intro t ht1 ht2; rw [hC3_sum] at ht2; exact hC3_cov t ht1 ht2
  obtain ⟨C4, hC4_el, hC4_sum, hC4_cov⟩ :=
    cover_mul_prime_pow_sym (by decide) (by clear * - hp4_223; omega) hndvd_C3_p4 hstep4 hC3_cov' a4
  have hC4_sub_n : C4 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨c3x, hc3x, k4, hk4, rfl⟩ := hC4_el d hd
    obtain ⟨c2x, hc2x, k3, hk3, rfl⟩ := hC3_el c3x hc3x
    obtain ⟨c1x, hc1x, k2, hk2, rfl⟩ := hC2_el c2x hc2x
    obtain ⟨b0, hb0, k1, hk1, rfl⟩ := hC1_el c1x hc1x
    obtain ⟨hb0_dvd, hb0_lt⟩ := hC0_div b0 hb0
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hb0_dvd
        (Nat.pow_dvd_pow p1 hk1)) (Nat.pow_dvd_pow p2 hk2))
        (Nat.pow_dvd_pow p3 hk3)) (Nat.pow_dvd_pow p4 hk4)
    · rw [hn_eq]
      have h1 : b0 * p1 ^ k1 < 12075 * p1 ^ a1 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb0_lt (pow_pos hp1_p.pos k1))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1_p.pos hk1))
      have h2 : b0 * p1 ^ k1 * p2 ^ k2 < 12075 * p1 ^ a1 * p2 ^ a2 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp2_p.pos k2))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hk2))
      have h3 : b0 * p1 ^ k1 * p2 ^ k2 * p3 ^ k3 < 12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp3_p.pos k3))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk3))
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 (pow_pos hp4_p.pos k4))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hk4))
  have hS4_ge : 11733 * 198 * 200 * 212 * 224 ≤ ∑ d ∈ C4, d := by
    rw [hC4_sum]
    exact Nat.mul_le_mul hSC3_ge (le_trans (by clear * - hp4_223; omega) (sigmaPE_ge_add_one ha4_pos))
  have hn_le_S4 : n ≤ 2 * (∑ d ∈ C4, d) := by
    rw [hn_eq, hC4_sum, hC3_sum, hC2_sum, hC1_sum, hC0_sum]
    have h1 : 12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤
        (2 * 11733) * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
        (sigmaPE_ge_pow p1 a1)) (sigmaPE_ge_pow p2 a2))
        (sigmaPE_ge_pow p3 a3)) (sigmaPE_ge_pow p4 a4)
    have h2 : (2 * 11733) * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
        2 * (11733 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
    rwa [h2] at h1
  have hDel_hi : Δ ≤ (∑ d ∈ C3, d) * sigmaPE p4 a4 - 18 := by
    rw [← hC4_sum]; clear * - h71_Del hn_le_S4 hS4_ge; omega
  obtain ⟨T, hT, hs⟩ := hC4_cov Δ hDel_big hDel_hi
  exact ⟨T, Finset.Subset.trans hT hC4_sub_n, hs⟩

private lemma h3_proof :
    H3Box3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  -- Unpack xs = [(3, 1), (5, 2), (7, 1), (23, eQ)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨pQ', eQ⟩, xs4, hQ, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases hQ with ⟨_, rfl, heQ_lo, _⟩
  change 1 ≤ eQ at heQ_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 2 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst he3; subst he5; subst he7
  -- Unpack ys = [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_195, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩
  have hn_eq : n = 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]; rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 2 * sigmaPE 7 1 = 992 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 2 * (sigmaPE 7 1 *
          (sigmaPE 23 eQ * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 2 * sigmaPE 7 1) *
          sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by ring
      _ = 992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 23) eQ
    have h2 := pow_pos hp1_p.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    have h5 := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp1_197 : 197 ≤ p1 := prime_ge_197 hp1_p hp1_195
  have hp2_199 : 199 ≤ p2 := by omega
  have hp3_211 : 211 ≤ p3 := prime_ge_211 hp3_p (by omega)
  have hp4_223 : 223 ≤ p4 := prime_ge_223 hp4_p (by omega)
  have hAb_raw : 2 * (525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 321 := by
    by_contra hge
    exact not_ab_of_tail_bounds (b1 := 321) (b2 := 323) (b3 := 325) (b4 := 327)
      (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) hAb_raw
  have hp2_lt : p2 < 411 := by
    by_contra hge
    exact not_ab_of_tail_bounds (b1 := 197) (b2 := 411) (b3 := 413) (b4 := 415)
      (by decide) (by decide) (by decide) (by decide)
      hp1_197 (by omega) (by omega) (by omega) (by norm_num) hAb_raw
  have hp3_lt : p3 < 891 := by
    by_contra hge
    exact not_ab_of_tail_bounds (b1 := 197) (b2 := 199) (b3 := 891) (b4 := 893)
      (by decide) (by decide) (by decide) (by decide)
      hp1_197 hp2_199 (by omega) (by omega) (by norm_num) hAb_raw
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have heQ_le6 : eQ ≤ 6 := by
    by_contra hgt
    have hq7 : 23 ^ 7 ≤ 23 ^ eQ := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 525 * 23 ^ 7 * 197 * 199 * 211 * 223 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hq7)
        (le_trans hp1_197 hp1_le_pow)) (le_trans hp2_199 hp2_le_pow))
        (le_trans hp3_211 hp3_le_pow)) (le_trans hp4_223 hp4_le_pow)
    have h2 : LIMIT ≤ 525 * 23 ^ 7 * 197 * 199 * 211 * 223 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    clear * - h1 h2 this; omega
  -- Proper-divisor deficiency of m3 = n / p4^a4
  have hm3_def : 992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    set m3 := 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    have hm3_pos : 0 < m3 := by
      dsimp only [m3]
      have := pow_pos (by decide : 0 < 23) eQ
      have := pow_pos hp1_p.pos a1; have := pow_pos hp2_p.pos a2; have := pow_pos hp3_p.pos a3; positivity
    have hm3_prop : m3 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨?_, ?_⟩
      · rw [hn_eq]; exact dvd_mul_right m3 _
      · rw [hn_eq]
        have hgt1 : 1 < p4 ^ a4 := by clear * - hp4_223 hp4_le_pow; omega
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hgt1 hm3_pos
    have hdef : ∑ d ∈ m3.properDivisors, d < m3 := hPrim m3 hm3_prop
    have hsplit : ∑ d ∈ m3.divisors, d = (∑ d ∈ m3.properDivisors, d) + m3 := by
      rw [← Nat.insert_self_properDivisors hm3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    let l3 : List (ℕ × ℕ) := [(3, 1), (5, 2), (7, 1), (23, eQ), (p1, a1), (p2, a2), (p3, a3)]
    have hl3_pr : ∀ x ∈ l3, x.1.Prime := by
      intro x hx
      simp only [l3, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · exact prime_23
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
    have hl3_pw : l3.Pairwise (fun x y => x.1 < y.1) := by
      dsimp only [l3]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h.elim⟩
      · intro y hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · intro y hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro y hy; rcases hy with rfl | rfl | rfl | rfl <;> omega
      · intro y hy; rcases hy with rfl | rfl | rfl <;> omega
      · intro y hy; rcases hy with rfl | rfl <;> omega
      · intro y hy; rcases hy with rfl; omega
    have hm3_prod : (l3.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod = m3 := by
      dsimp only [l3, m3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hs3_eq : ∑ d ∈ m3.divisors, d =
        992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [← hm3_prod, sum_divisors_eq_prod_sigmaPE l3 hl3_pr hl3_pw]
      dsimp only [l3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have hc : sigmaPE 3 1 * sigmaPE 5 2 * sigmaPE 7 1 = 992 := by decide
      calc sigmaPE 3 1 * (sigmaPE 5 2 * (sigmaPE 7 1 *
            (sigmaPE 23 eQ * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1))))))
          = (sigmaPE 3 1 * sigmaPE 5 2 * sigmaPE 7 1) *
            sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
        _ = 992 * sigmaPE 23 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
    rw [← hs3_eq]; clear * - hdef hsplit; omega
  -- Excess Δ = σ(n) - 2n satisfies 71 * Δ < n and Δ % 4 = 2
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have h71_Del : 71 * Δ < n := by
    have h := sigma_mul_71_lt_143n (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
      hp1_197 hp2_199 hp3_211 hp4_223
    rw [← hn_eq, ← hsig_eq] at h
    clear * - h hAb_div; dsimp only [Δ]; omega
  have hDel_mod4 : Δ % 4 = 2 := by
    have hsig4 : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 992) _) _) _) _) _
    have hn_odd : Odd n := by
      rw [hn_eq]
      have h525 : Odd 525 := ⟨262, rfl⟩
      have h23 : Odd (23 ^ eQ) := Odd.pow ⟨11, rfl⟩
      exact ((((h525.mul h23).mul (hp1_odd.pow)).mul (hp2_odd.pow)).mul (hp3_odd.pow)).mul (hp4_odd.pow)
    obtain ⟨k, hk⟩ := hsig4
    obtain ⟨r, hr⟩ := hn_odd
    clear * - hk hr hAb_div; dsimp only [Δ]; omega
  -- Main case split: Δ ≥ 18 vs Δ ∈ {2, 6, 10, 14}
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 18 ≤ Δ
    · by_cases heQ1 : eQ = 1
      · have hn_eq1 : n = 12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
          rw [hn_eq, heQ1]; ring
        have hAb_raw1 : 2 * (12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
            23808 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
          have hc : 992 * sigmaPE 23 1 = 23808 := by decide
          rw [heQ1] at hAb_raw
          have h1 : 992 * sigmaPE 23 1 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
              23808 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by rw [hc]
          have h2 : 525 * 23 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 =
              12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
          rwa [h1, h2] at hAb_raw
        have hm3_def1 : 23808 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
            2 * (12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
          have hc : 992 * sigmaPE 23 1 = 23808 := by decide
          rw [heQ1] at hm3_def
          have h1 : 992 * sigmaPE 23 1 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
              23808 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
          have h2 : 525 * 23 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 =
              12075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
          rwa [h1, h2] at hm3_def
        exact big_delta_cov_eQ_eq1 ha1_pos ha2_pos ha3_pos ha4_pos hp1_p hp2_p hp3_p hp4_p
          hp1_197 hp2_199 hp3_211 hp4_223 hp1_lt hp2_lt hp3_lt hp12 hp23 hp34
          hn_eq1 hn_lt hAb_raw1 hm3_def1 h71_Del hDel_big
      · exact big_delta_cov_eQ_ge2 (by omega) ha1_pos ha2_pos ha3_pos ha4_pos
          hp1_p hp2_p hp3_p hp4_p hp1_197 hp2_199 hp3_211 hp4_223 hp1_lt hp2_lt hp3_lt hp12 hp23 hp34
          hn_eq hn_lt h71_Del hDel_big
    · have hsmall : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 := by clear * - hDel_big hDel_mod4; omega
      have h525_dvd : 525 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_right 525 _) _) _) _) _
      have hn_gt525 : 525 < n := by
        rw [hn_eq]
        have hq : 23 ≤ 23 ^ eQ := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) heQ_lo
        have h1 : 525 * 23 * 197 * 199 * 211 * 223 ≤ 525 * 23 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 525 hq)
            (le_trans hp1_197 hp1_le_pow)) (le_trans hp2_199 hp2_le_pow))
            (le_trans hp3_211 hp3_le_pow)) (le_trans hp4_223 hp4_le_pow)
        clear * - h1; omega
      rcases hsmall with hD2 | hD6 | hD10 | hD14
      · exact False.elim (small_delta_elim (Or.inl rfl) heQ_lo heQ_le6 ha1_pos ha2_pos ha3_pos ha4_pos
          hp1_p hp2_p hp3_p hp4_p hp1_197 hp2_199 hp3_211 hp4_223 hp1_lt hp2_lt hp3_lt hp12 hp23 hp34
          hn_eq hn_lt hsig_eq hAb_div hD2 hm3_def)
      · refine ⟨{1, 5}, ?_, by rw [hD6]; decide⟩
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_properDivisors]
        rcases hd with rfl | rfl
        · exact ⟨one_dvd n, by clear * - hn_gt525; omega⟩
        · exact ⟨dvd_trans (by decide : 5 ∣ 525) h525_dvd, by clear * - hn_gt525; omega⟩
      · refine ⟨{3, 7}, ?_, by rw [hD10]; decide⟩
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_properDivisors]
        rcases hd with rfl | rfl
        · exact ⟨dvd_trans (by decide : 3 ∣ 525) h525_dvd, by clear * - hn_gt525; omega⟩
        · exact ⟨dvd_trans (by decide : 7 ∣ 525) h525_dvd, by clear * - hn_gt525; omega⟩
      · exact False.elim (small_delta_elim (Or.inr rfl) heQ_lo heQ_le6 ha1_pos ha2_pos ha3_pos ha4_pos
          hp1_p hp2_p hp3_p hp4_p hp1_197 hp2_199 hp3_211 hp4_223 hp1_lt hp2_lt hp3_lt hp12 hp23 hp34
          hn_eq hn_lt hsig_eq hAb_div hD14 hm3_def)
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Cutoff195P23H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 :=
  ⟨Erdos470Cutoff165P23P163H1.main_proof,
   Erdos470Cutoff183P23P181H2.main_proof,
   Erdos470Cutoff195P23H3.h3_proof⟩
