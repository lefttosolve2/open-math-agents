import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-83 `H2` Closure

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2`:
`closes [(3, 3, true), (7, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false)] 83 4 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main 447d085ab5a4`, blob `80782794ca802af234b365a5aef748462c7f37f4`).
- Adapts certified `[46, S - 46]` interval-seed lifting, disjoint-union prime-power lifting,
  small-divisor exclusion lists, and `27 ∣ n` / `7 ∣ n` modular excess pruning from earlier
  accepted Erdős #470 proofs (cutoff-81 / cutoff-91 / cutoff-295).
-/

namespace Erdos470Cutoff83H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Divisor-sum arithmetic and unconditional prefix/tail bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_zero (p : ℕ) : sigmaPE p 0 = 1 := rfl
private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = 1 + p := by simp [sigmaPE]

private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    have h1 : sigmaPE p (k + 2) = sigmaPE p (k + 1) + p ^ (k + 2) := rfl
    have h2 : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    calc sigmaPE p (k + 2) = sigmaPE p (k + 1) + p ^ (k + 2) := h1
      _ = (1 + p * sigmaPE p k) + p * p ^ (k + 1) := by rw [ih, pow_succ']
      _ = 1 + p * (sigmaPE p k + p ^ (k + 1)) := by ring
      _ = 1 + p * sigmaPE p (k + 1) := by rw [h2]

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    have : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    omega

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ k =>
    have : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    omega

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have hstep : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    rw [hstep, mul_add]
    have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
    have hmul : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p * p ^ (k + 1) := by
      have : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (k + 1) + p ^ (k + 1)
          = (p - 1 + 1) * p ^ (k + 1) := by ring
        _ = p * p ^ (k + 1) := by rw [this]
    omega

private lemma sigmaPE_mul_sub_le_of_le {b p : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    (b - 1) * sigmaPE p e < b * p ^ e := by
  have hp2 : 2 ≤ p := le_trans hb hbp
  have h1 : (p - 1) * sigmaPE p e < p * p ^ e := sigmaPE_mul_sub_lt hp2 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    zify [show 1 ≤ b by omega, show 1 ≤ p by omega]; nlinarith
  have h3 : (b - 1) * sigmaPE p e * p < b * p ^ e * p := by
    calc (b - 1) * sigmaPE p e * p
        = ((b - 1) * p) * sigmaPE p e := by ring
      _ ≤ (b * (p - 1)) * sigmaPE p e := Nat.mul_le_mul_right _ h2
      _ = b * ((p - 1) * sigmaPE p e) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = b * p ^ e * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hgt : ∀ x ∈ l, p < x.1) (hprimes : ∀ x ∈ l, x.1.Prime) :
    Nat.Coprime p ((l.map fun (q, a) => q ^ a).prod) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd_p : hd.1.Prime := hprimes hd List.mem_cons_self
    have hne : p ≠ hd.1 := ne_of_lt (hgt hd List.mem_cons_self)
    have hcop1 : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd_p).mpr hne).pow_right hd.2
    exact hcop1.mul_right (ih (fun x hx => hgt x (List.mem_cons_of_mem _ hx))
      (fun x hx => hprimes x (List.mem_cons_of_mem _ hx)))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ ((l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod).divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hpr, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hpr (p, e) List.mem_cons_self
    have hgt : ∀ x ∈ tl, p < x.1 := (List.pairwise_cons.mp hpw).1
    have hpr_tl : ∀ x ∈ tl, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have hpw_tl : tl.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp hpw).2
    have hcop : Nat.Coprime (p ^ e) ((tl.map fun (q, a) => q ^ a).prod) :=
      (coprime_prod_prime_pow hp hgt hpr_tl).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl hpr_tl hpw_tl]

private lemma mul_lt_mul_pos {a b c d : ℕ} (h1 : a < b) (h2 : c < d) (hb : 0 < b) (hc : 0 < c) :
    a * c < b * d :=
  lt_trans (Nat.mul_lt_mul_of_pos_right h1 hc) (Nat.mul_lt_mul_of_pos_left h2 hb)

private lemma prime_ge_89 {p : ℕ} (hp : p.Prime) (h : 85 ≤ p) : 89 ≤ p := by
  by_contra hlt
  have hcases : p = 85 ∨ p = 86 ∨ p = 87 ∨ p = 88 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_97 {p : ℕ} (hp : p.Prime) (h : 91 ≤ p) : 97 ≤ p := by
  by_contra hlt
  have hcases : p = 91 ∨ p = 92 ∨ p = 93 ∨ p = 94 ∨ p = 95 ∨ p = 96 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_101 {p : ℕ} (hp : p.Prime) (h : 99 ≤ p) : 101 ≤ p := by
  by_contra hlt
  have hcases : p = 99 ∨ p = 100 := by omega
  rcases hcases with rfl | rfl <;> norm_num at hp

private lemma sigma_B_lt (e19 e23 e31 e59 : ℕ) :
    1627857 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59) <
    3197092 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59) := by
  have h19 : 18 * sigmaPE 19 e19 < 19 * 19 ^ e19 := by simpa using sigmaPE_mul_sub_lt (p := 19) (by omega) e19
  have h23 : 22 * sigmaPE 23 e23 < 23 * 23 ^ e23 := by simpa using sigmaPE_mul_sub_lt (p := 23) (by omega) e23
  have h31 : 30 * sigmaPE 31 e31 < 31 * 31 ^ e31 := by simpa using sigmaPE_mul_sub_lt (p := 31) (by omega) e31
  have h59 : 58 * sigmaPE 59 e59 < 59 * 59 ^ e59 := by simpa using sigmaPE_mul_sub_lt (p := 59) (by omega) e59
  have h1 := mul_lt_mul_pos h19 h23 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have h2 := mul_lt_mul_pos h1 h31 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have h3 := mul_lt_mul_pos h2 h59 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < 189 * 320 by omega)
  have hmul : 80 * (1627857 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59)) <
      80 * (3197092 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59)) := by
    calc 80 * (1627857 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59))
        = ((((18 * sigmaPE 19 e19) * (22 * sigmaPE 23 e23)) * (30 * sigmaPE 31 e31)) * (58 * sigmaPE 59 e59)) * (189 * 320) := by ring
      _ < ((((19 * 19 ^ e19) * (23 * 23 ^ e23)) * (31 * 31 ^ e31)) * (59 * 59 ^ e59)) * (189 * 320) := h4
      _ = 80 * (3197092 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma sigma_mul_10_lt_21n {B sB p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hBpos : 0 < B)
    (hB_lt : 1627857 * sB < 3197092 * B)
    (hp1 : 83 ≤ p1) (hp2 : 89 ≤ p2) (hp3 : 97 ≤ p3) (hp4 : 101 ≤ p4) :
    10 * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
    21 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h1 := sigmaPE_mul_sub_le_of_le (b := 83) (by omega) hp1 a1
  have h2 := sigmaPE_mul_sub_le_of_le (b := 89) (by omega) hp2 a2
  have h3 := sigmaPE_mul_sub_le_of_le (b := 97) (by omega) hp3 a3
  have h4 := sigmaPE_mul_sub_le_of_le (b := 101) (by omega) hp4 a4
  have h12 := mul_lt_mul_pos h1 h2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have h123 := mul_lt_mul_pos h12 h3 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have h1234 := mul_lt_mul_pos h123 h4 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have hAll := mul_lt_mul_pos hB_lt h1234 (by positivity)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
  have hconst : 10 * (3197092 * 83 * 89 * 97 * 101) ≤ 21 * (1627857 * 82 * 88 * 96 * 100) := by decide
  have hmul : (1627857 * 82 * 88 * 96 * 100) * (10 * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) <
      (1627857 * 82 * 88 * 96 * 100) * (21 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    calc (1627857 * 82 * 88 * 96 * 100) * (10 * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4))
        = 10 * ((1627857 * sB) * ((((82 * sigmaPE p1 a1) * (88 * sigmaPE p2 a2)) * (96 * sigmaPE p3 a3)) * (100 * sigmaPE p4 a4))) := by ring
      _ < 10 * ((3197092 * B) * ((((83 * p1 ^ a1) * (89 * p2 ^ a2)) * (97 * p3 ^ a3)) * (101 * p4 ^ a4))) :=
          Nat.mul_lt_mul_of_pos_left hAll (by omega)
      _ = (10 * (3197092 * 83 * 89 * 97 * 101)) * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (21 * (1627857 * 82 * 88 * 96 * 100)) * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ hconst
      _ = (1627857 * 82 * 88 * 96 * 100) * (21 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma p1_le_217_uncond {B sB p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hBpos : 0 < B)
    (hB_lt : 1627857 * sB < 3197092 * B)
    (hp1_odd : Odd p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 ≤ 217 := by
  by_contra hgt
  rcases hp1_odd with ⟨m, rfl⟩
  have h1 : 219 ≤ 2 * m + 1 := by omega
  have h2 : 221 ≤ p2 := by omega
  have h3 : 223 ≤ p3 := by omega
  have h4 : 225 ≤ p4 := by omega
  have s1 := sigmaPE_mul_sub_le_of_le (b := 219) (by omega) h1 a1
  have s2 := sigmaPE_mul_sub_le_of_le (b := 221) (by omega) h2 a2
  have s3 := sigmaPE_mul_sub_le_of_le (b := 223) (by omega) h3 a3
  have s4 := sigmaPE_mul_sub_le_of_le (b := 225) (by omega) h4 a4
  have s12 := mul_lt_mul_pos s1 s2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s123 := mul_lt_mul_pos s12 s3 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s1234 := mul_lt_mul_pos s123 s4 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have sAll := mul_lt_mul_pos hB_lt s1234 (by positivity)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
  have hconst : 3197092 * 219 * 221 * 223 * 225 ≤ 2 * 1627857 * 218 * 220 * 222 * 224 := by decide
  have hcontr : (1627857 * 218 * 220 * 222 * 224) * (2 * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      (1627857 * 218 * 220 * 222 * 224) * (2 * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    calc (1627857 * 218 * 220 * 222 * 224) * (2 * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
        < (1627857 * 218 * 220 * 222 * 224) * (sB * sigmaPE (2 * m + 1) a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :=
          Nat.mul_lt_mul_of_pos_left hAb (by omega)
      _ = (1627857 * sB) * ((((218 * sigmaPE (2 * m + 1) a1) * (220 * sigmaPE p2 a2)) * (222 * sigmaPE p3 a3)) * (224 * sigmaPE p4 a4)) := by ring
      _ < (3197092 * B) * ((((219 * (2 * m + 1) ^ a1) * (221 * p2 ^ a2)) * (223 * p3 ^ a3)) * (225 * p4 ^ a4)) := sAll
      _ = (3197092 * 219 * 221 * 223 * 225) * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (2 * 1627857 * 218 * 220 * 222 * 224) * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ hconst
      _ = (1627857 * 218 * 220 * 222 * 224) * (2 * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact lt_irrefl _ hcontr

private lemma abund_lo_strict2 {M sM lo p1 a1 p2 a2 : ℕ}
    (hlo : 2 ≤ lo) (h1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (hsM : 0 < sM)
    (hAb : 2 * (M * p1 ^ a1 * p2 ^ a2) < sM * sigmaPE p1 a1 * sigmaPE p2 a2) :
    2 * M * (lo - 1) * (lo + 1) < sM * lo * (lo + 2) := by
  have hlo1 : 0 < lo - 1 := by omega
  have hlo0 : 0 < lo := by omega
  have hp1p : 0 < p1 := by omega
  have hp2p : 0 < p2 := by omega
  have h2 : lo + 2 ≤ p2 := by omega
  have s1 := sigmaPE_mul_sub_le_of_le hlo h1 a1
  have s2 := sigmaPE_mul_sub_le_of_le (b := lo + 2) (by omega) h2 a2
  have s12 := mul_lt_mul_pos s1 s2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have hsub : lo + 2 - 1 = lo + 1 := by omega
  rw [hsub] at s12
  have hfin : (2 * M * (lo - 1) * (lo + 1)) * (p1 ^ a1 * p2 ^ a2) <
      (sM * lo * (lo + 2)) * (p1 ^ a1 * p2 ^ a2) := by
    calc (2 * M * (lo - 1) * (lo + 1)) * (p1 ^ a1 * p2 ^ a2)
        = ((lo - 1) * (lo + 1)) * (2 * (M * p1 ^ a1 * p2 ^ a2)) := by ring
      _ < ((lo - 1) * (lo + 1)) * (sM * sigmaPE p1 a1 * sigmaPE p2 a2) :=
          Nat.mul_lt_mul_of_pos_left hAb (by positivity)
      _ = sM * (((lo - 1) * sigmaPE p1 a1) * ((lo + 1) * sigmaPE p2 a2)) := by ring
      _ < sM * ((lo * p1 ^ a1) * ((lo + 2) * p2 ^ a2)) := Nat.mul_lt_mul_of_pos_left s12 hsM
      _ = (sM * lo * (lo + 2)) * (p1 ^ a1 * p2 ^ a2) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma abund_lo_strict3 {M sM lo p1 a1 p2 a2 p3 a3 : ℕ}
    (hlo : 2 ≤ lo) (h1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (hsM : 0 < sM)
    (hAb : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) < sM * lo * (lo + 2) * (lo + 4) := by
  have hlo1 : 0 < lo - 1 := by omega
  have hlo0 : 0 < lo := by omega
  have hp1p : 0 < p1 := by omega
  have hp2p : 0 < p2 := by omega
  have hp3p : 0 < p3 := by omega
  have h2 : lo + 2 ≤ p2 := by omega
  have h3 : lo + 4 ≤ p3 := by omega
  have s1 := sigmaPE_mul_sub_le_of_le hlo h1 a1
  have s2 := sigmaPE_mul_sub_le_of_le (b := lo + 2) (by omega) h2 a2
  have s3 := sigmaPE_mul_sub_le_of_le (b := lo + 4) (by omega) h3 a3
  have s12 := mul_lt_mul_pos s1 s2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s123 := mul_lt_mul_pos s12 s3 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have hsub2 : lo + 2 - 1 = lo + 1 := by omega
  have hsub4 : lo + 4 - 1 = lo + 3 := by omega
  rw [hsub2, hsub4] at s123
  have hfin : (2 * M * (lo - 1) * (lo + 1) * (lo + 3)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      (sM * lo * (lo + 2) * (lo + 4)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    calc (2 * M * (lo - 1) * (lo + 1) * (lo + 3)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
        = ((lo - 1) * (lo + 1) * (lo + 3)) * (2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by ring
      _ < ((lo - 1) * (lo + 1) * (lo + 3)) * (sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :=
          Nat.mul_lt_mul_of_pos_left hAb (by positivity)
      _ = sM * ((((lo - 1) * sigmaPE p1 a1) * ((lo + 1) * sigmaPE p2 a2)) * ((lo + 3) * sigmaPE p3 a3)) := by ring
      _ < sM * (((lo * p1 ^ a1) * ((lo + 2) * p2 ^ a2)) * ((lo + 4) * p3 ^ a3)) :=
          Nat.mul_lt_mul_of_pos_left s123 hsM
      _ = (sM * lo * (lo + 2) * (lo + 4)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma abund_lo_strict4 {M sM lo p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hlo : 2 ≤ lo) (h1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (hsM : 0 < sM)
    (hAb : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) < sM * lo * (lo + 2) * (lo + 4) * (lo + 6) := by
  have hlo1 : 0 < lo - 1 := by omega
  have hlo0 : 0 < lo := by omega
  have hp1p : 0 < p1 := by omega
  have hp2p : 0 < p2 := by omega
  have hp3p : 0 < p3 := by omega
  have hp4p : 0 < p4 := by omega
  have h2 : lo + 2 ≤ p2 := by omega
  have h3 : lo + 4 ≤ p3 := by omega
  have h4 : lo + 6 ≤ p4 := by omega
  have s1 := sigmaPE_mul_sub_le_of_le hlo h1 a1
  have s2 := sigmaPE_mul_sub_le_of_le (b := lo + 2) (by omega) h2 a2
  have s3 := sigmaPE_mul_sub_le_of_le (b := lo + 4) (by omega) h3 a3
  have s4 := sigmaPE_mul_sub_le_of_le (b := lo + 6) (by omega) h4 a4
  have s12 := mul_lt_mul_pos s1 s2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s123 := mul_lt_mul_pos s12 s3 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s1234 := mul_lt_mul_pos s123 s4 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have hsub2 : lo + 2 - 1 = lo + 1 := by omega
  have hsub4 : lo + 4 - 1 = lo + 3 := by omega
  have hsub6 : lo + 6 - 1 = lo + 5 := by omega
  rw [hsub2, hsub4, hsub6] at s1234
  have hfin : (2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      (sM * lo * (lo + 2) * (lo + 4) * (lo + 6)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    calc (2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
        = ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) * (2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
      _ < ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) * (sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :=
          Nat.mul_lt_mul_of_pos_left hAb (by positivity)
      _ = sM * (((((lo - 1) * sigmaPE p1 a1) * ((lo + 1) * sigmaPE p2 a2)) * ((lo + 3) * sigmaPE p3 a3)) * ((lo + 5) * sigmaPE p4 a4)) := by ring
      _ < sM * ((((lo * p1 ^ a1) * ((lo + 2) * p2 ^ a2)) * ((lo + 4) * p3 ^ a3)) * ((lo + 6) * p4 ^ a4)) :=
          Nat.mul_lt_mul_of_pos_left s1234 hsM
      _ = (sM * lo * (lo + 2) * (lo + 4) * (lo + 6)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

/- ### Part 2: Three 31-divisor `[46, S - 46]` seeds, symmetric lifting, and `Δ ≥ 46` closure -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (acc : List (ℕ × ℕ)) (iv : ℕ × ℕ) : List (ℕ × ℕ) :=
  match acc with
  | [] => [iv]
  | (a, b) :: rest =>
    if iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {acc : List (ℕ × ℕ)} {iv : ℕ × ℕ}
    (hacc : ValidIvs S acc)
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t) :
    ValidIvs S (pushIv acc iv) := by
  cases acc with
  | nil =>
    intro j hj
    simp only [pushIv, List.mem_singleton] at hj
    subst hj; exact hiv
  | cons hd rest =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with hle
    · intro j hj t ht1 ht2
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hmem
      · by_cases htb : t ≤ b
        · exact hacc (a, b) List.mem_cons_self t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ hmem) t ht1 ht2
    · intro j hj t ht1 ht2
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hmem
      · exact hiv t ht1 ht2
      · exact hacc j (List.mem_cons.mpr hmem) t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, acc => acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv acc y)
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv acc x)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv acc x)
    else mergeIvsRev fuel (x :: xs) ys (pushIv acc y)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, _, _, _, _, _, hacc => hacc
  | _ + 1, [], [], _, _, _, hacc => hacc
  | fuel + 1, [], y :: ys, acc, hxs, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv acc y) hxs
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv hacc (hys y List.mem_cons_self))
  | fuel + 1, x :: xs, [], acc, hxs, hys, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv acc x)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
      (validIvs_pushIv hacc (hxs x List.mem_cons_self))
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv acc x)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv hacc (hxs x List.mem_cons_self))
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv acc y)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv hacc (hys y List.mem_cons_self))

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  let shifted := ivs.map (fun iv => (iv.1 + x, iv.2 + x))
  (mergeIvsRev (ivs.length + shifted.length + 1) ivs shifted []).reverse

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (hvalid : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  have h1 : ValidIvs (insert x S) ivs := by
    intro iv hiv t ht1 ht2
    obtain ⟨T, hT, hsum⟩ := hvalid iv hiv t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hsum⟩
  have h2 : ValidIvs (insert x S) (ivs.map fun iv => (iv.1 + x, iv.2 + x)) := by
    intro iv hiv t ht1 ht2
    obtain ⟨iv0, hiv0, rfl⟩ := List.mem_map.mp hiv
    obtain ⟨T, hT, hsum⟩ := hvalid iv0 hiv0 (t - x) (by omega) (by omega)
    have hxT : x ∉ T := fun h => hx (hT h)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hxT, hsum]; omega
  have hnil : ValidIvs (insert x S) [] := fun _ h => absurd h (List.not_mem_nil)
  have hm := validIvs_mergeIvsRev (ivs.length + (ivs.map fun iv => (iv.1 + x, iv.2 + x)).length + 1)
    ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x)) [] h1 h2 hnil
  intro iv hiv
  exact hm iv (List.mem_reverse.mp hiv)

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

private def checkSeed (B sumB : ℕ) (L : List ℕ) : Bool :=
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (B % d = 0) && decide (d < B)) &&
  decide (L.sum = sumB) &&
  ivs.any (fun iv => decide (iv.1 ≤ 46) && decide (sumB - 46 ≤ iv.2))

private lemma seed_sound {B sumB : ℕ} {L : List ℕ} (h : checkSeed B sumB L = true) :
    (∀ d ∈ L.toFinset, d ∣ B ∧ d < B) ∧
    ∑ d ∈ L.toFinset, d = sumB ∧
    ∀ t, 46 ≤ t → t ≤ sumB - 46 → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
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

private def divsBase : List ℕ :=
[
  27531, 11799, 9177, 4347, 3933, 3591, 3059, 1449, 1311, 1197, 621,
  513, 483, 437, 399, 207, 189, 171, 161, 133, 69, 63,
  57, 27, 23, 21, 19, 9, 7, 3, 1
]

private def divs19 : List ℕ :=
[
  44919, 19251, 14973, 6417, 5859, 4991, 4347, 2139, 1953, 1449, 837,
  713, 651, 621, 483, 279, 217, 207, 189, 161, 93, 69,
  63, 31, 27, 23, 21, 9, 7, 3, 1
]

private def divs23 : List ℕ :=
[
  37107, 15903, 12369, 5859, 5301, 4123, 3591, 1953, 1767, 1197, 837,
  651, 589, 513, 399, 279, 217, 189, 171, 133, 93, 63,
  57, 31, 27, 21, 19, 9, 7, 3, 1
]

private lemma seed_base_ok : checkSeed 82593 71007 divsBase = true := by decide +kernel
private lemma seed_19_ok : checkSeed 134757 111003 divs19 = true := by decide +kernel
private lemma seed_23_ok : checkSeed 111321 93479 divs23 = true := by decide +kernel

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
        have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
        have hT2'_sum : ∑ d ∈ T2', d = q * a := by
          rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
            ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
      · have hqSA_add : q * (SA - L) + q * L = q * SA := by
          rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ SA)]
        have ht_ge : q * SA + L ≤ t := by omega
        have hr_lo : L ≤ t - q * SA := by omega
        have hr_hi : t - q * SA ≤ SU - L := by omega
        obtain ⟨T1, hT1, hs1⟩ := hU (t - q * SA) hr_lo hr_hi
        have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
        refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma symCov_mul_prime_pow_disjoint {N q Bq SU : ℕ} {U A : Finset ℕ}
    (hN : 0 < N) (hq : 2 ≤ q) (hBq_dvd : Bq ∣ N) (hBq_ndvd : ¬ q ∣ Bq)
    (hU_sub : ∀ u ∈ U, u ∣ Bq ∧ u < Bq)
    (hU_sum : ∑ d ∈ U, d = SU)
    (hU_step : 2 * 46 + q * 46 ≤ SU + 1)
    (hU_cov : ∀ t, 46 ≤ t → t ≤ SU - 46 → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA_sub : A ⊆ N.properDivisors)
    (hA_ratio : 71007 * N ≤ 82593 * (∑ d ∈ A, d))
    (hA_2L : 92 ≤ ∑ d ∈ A, d)
    (hA_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ A, d) - 46 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (k : ℕ) :
    ∃ A' : Finset ℕ,
      A' ⊆ (N * q ^ k).properDivisors ∧
      71007 * (N * q ^ k) ≤ 82593 * (∑ d ∈ A', d) ∧
      92 ≤ ∑ d ∈ A', d ∧
      ∀ t, 46 ≤ t → t ≤ (∑ d ∈ A', d) - 46 → ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  have hU_ndvd : ∀ u ∈ U, ¬ q ∣ u := fun u hu hqu => hBq_ndvd (dvd_trans hqu (hU_sub u hu).1)
  have hBq_le : Bq ≤ N := Nat.le_of_dvd hN hBq_dvd
  induction k with
  | zero =>
    refine ⟨A, by simpa using hA_sub, by simpa using hA_ratio, hA_2L, hA_cov⟩
  | succ m ih =>
    obtain ⟨Am, hAm_sub, hAm_ratio, hAm_2L, hAm_cov⟩ := ih
    obtain ⟨A', hA'_el, hA'_sum, hA'_cov⟩ := symCov_mul_prime_disjoint (L := 46) (by omega) hq
      hU_ndvd (by rwa [hU_sum]) hAm_2L (by simpa [hU_sum] using hU_cov) hAm_cov
    have hpow : N * q ^ (m + 1) = (N * q ^ m) * q := by rw [pow_succ]; ring
    refine ⟨A', ?_, ?_, ?_, ?_⟩
    · intro d hd
      rw [Nat.mem_properDivisors, hpow]
      rcases hA'_el d hd with hdU | ⟨x, hx, rfl⟩
      · obtain ⟨hdBq, hdlt⟩ := hU_sub d hdU
        have hqpow_pos : 0 < q ^ m := pow_pos (by omega) m
        have hle_Nm : N ≤ N * q ^ m := Nat.le_mul_of_pos_right N hqpow_pos
        have hlt_Nmq : Bq < (N * q ^ m) * q := by nlinarith
        exact ⟨dvd_trans hdBq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hBq_dvd _) _), lt_trans hdlt hlt_Nmq⟩
      · have hx' := Nat.mem_properDivisors.mp (hAm_sub hx)
        exact ⟨Nat.mul_dvd_mul_right hx'.1 q, Nat.mul_lt_mul_of_pos_right hx'.2 (by omega)⟩
    · rw [hpow, hA'_sum]
      have h1 : 71007 * ((N * q ^ m) * q) = q * (71007 * (N * q ^ m)) := by ring
      have h2 : q * (82593 * (∑ d ∈ Am, d)) ≤ 82593 * ((∑ d ∈ U, d) + q * (∑ d ∈ Am, d)) := by nlinarith
      exact le_trans (by rw [h1]; exact Nat.mul_le_mul_left q hAm_ratio) h2
    · rw [hA'_sum]; nlinarith
    · rw [hA'_sum]; exact hA'_cov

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
    refine ⟨A, fun d hd => ⟨d, hd, 0, le_refl 0, by simp⟩, by simp [sigmaPE, S], ?_⟩
    simpa [sigmaPE, S] using hcov
  | succ m ih =>
    obtain ⟨Bm, hBm_el, hBm_sum, hBm_cov⟩ := ih
    have hBm_2L : 2 * L ≤ ∑ d ∈ Bm, d := by
      rw [hBm_sum]
      have : 1 ≤ sigmaPE p m := sigmaPE_pos p m
      nlinarith
    obtain ⟨B, hB_el, hB_sum, hB_cov⟩ :=
      symCov_mul_prime_disjoint hL hp hndvd hstep hBm_2L hcov (by rw [hBm_sum]; exact hBm_cov)
    have hsum_eq : S + p * (S * sigmaPE p m) = S * sigmaPE p (m + 1) := by
      rw [sigmaPE_succ_eq]; ring
    refine ⟨B, ?_, ?_, ?_⟩
    · intro d hd
      rcases hB_el d hd with hdA | ⟨x, hxBm, rfl⟩
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hyA, j, hj, rfl⟩ := hBm_el x hxBm
        exact ⟨y, hyA, j + 1, by omega, by rw [pow_succ]; ring⟩
    · rw [hB_sum, hBm_sum]; exact hsum_eq
    · rw [hBm_sum, hsum_eq] at hB_cov; exact hB_cov

private lemma lift_step_prime_pow {M p a : ℕ} {A : Finset ℕ}
    (hp : 2 ≤ p) (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hA_sub : A ⊆ M.properDivisors)
    (hA_rat : 71007 * M ≤ 82593 * (∑ d ∈ A, d))
    (hstep : 2 * 46 + p * 46 ≤ (∑ d ∈ A, d) + 1)
    (hA_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ A, d) - 46 → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      A' ⊆ (M * p ^ a).properDivisors ∧
      71007 * (M * p ^ a) ≤ 82593 * (∑ d ∈ A', d) ∧
      ∀ t, 46 ≤ t → t ≤ (∑ d ∈ A', d) - 46 → ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  obtain ⟨B, hB_el, hB_sum, hB_cov⟩ := cover_mul_prime_pow_sym (L := 46) (by omega) hp hndvd hstep hA_cov a
  refine ⟨B, ?_, ?_, ?_⟩
  · intro d hd
    rw [Nat.mem_properDivisors]
    obtain ⟨x, hxA, j, hj, rfl⟩ := hB_el d hd
    have hx' := Nat.mem_properDivisors.mp (hA_sub hxA)
    have hjd : p ^ j ∣ p ^ a := Nat.pow_dvd_pow p hj
    have hjle : p ^ j ≤ p ^ a := Nat.pow_le_pow_right (by omega) hj
    have hjpos : 0 < p ^ j := pow_pos (by omega) j
    exact ⟨Nat.mul_dvd_mul hx'.1 hjd,
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx'.2 hjpos) (Nat.mul_le_mul_left M hjle)⟩
  · rw [hB_sum]
    have hpg := sigmaPE_ge_pow p a
    calc 71007 * (M * p ^ a) = (71007 * M) * p ^ a := by ring
      _ ≤ (82593 * (∑ d ∈ A, d)) * sigmaPE p a := Nat.mul_le_mul hA_rat hpg
      _ = 82593 * ((∑ d ∈ A, d) * sigmaPE p a) := by ring
  · rw [hB_sum]; exact hB_cov

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsum_add : (∑ d ∈ n.properDivisors \ T, d) + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private lemma close_ge46 {e19 e23 e31 e59 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he59 : 1 ≤ e59)
    (hp1_83 : 83 ≤ p1) (hp1_le217 : p1 ≤ 217) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_97 : 97 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_101 : 101 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hn_lt : 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hsum_eq : ∑ d ∈ (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hAb : 2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (h10_lt : 10 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      21 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hge46 : 46 ≤ 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) :
    (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Pseudoperfect := by
  set B := 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59
  set M1 := B * p1 ^ a1
  set M2 := M1 * p2 ^ a2
  set M3 := M2 * p3 ^ a3
  set n := M3 * p4 ^ a4
  have h19g : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 19) he19
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 23) he23
  have h31g : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 31) he31
  have h59g : 59 ≤ 59 ^ e59 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 59) he59
  have hp1a_ge : 83 ≤ p1 ^ a1 := le_trans hp1_83 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2a_ge : 89 ≤ p2 ^ a2 := le_trans hp2_89 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3a_ge : 97 ≤ p3 ^ a3 := le_trans hp3_97 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4a_ge : 101 ≤ p4 ^ a4 := le_trans hp4_101 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hB_ge : 151062597 ≤ B :=
    le_trans (by decide : 151062597 ≤ 189 * 19 * 23 * 31 * 59)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19g) h23g) h31g) h59g)
  have hM1_ge : 12538195551 ≤ M1 := le_trans (by decide : 12538195551 ≤ 151062597 * 83) (Nat.mul_le_mul hB_ge hp1a_ge)
  have hM2_ge : 1115899404039 ≤ M2 := le_trans (by decide : 1115899404039 ≤ 12538195551 * 89) (Nat.mul_le_mul hM1_ge hp2a_ge)
  have hM3_ge : 108242242191783 ≤ M3 := le_trans (by decide : 108242242191783 ≤ 1115899404039 * 97) (Nat.mul_le_mul hM2_ge hp3a_ge)
  have ndvd_of_cop : ∀ {X q : ℕ} {S : Finset ℕ}, S ⊆ X.properDivisors → Nat.Coprime X q → 2 ≤ q → ∀ d ∈ S, ¬ q ∣ d := by
    intro X q S hS hcop hq2 d hd hqd
    have hqX : q ∣ X := dvd_trans hqd (Nat.mem_properDivisors.mp (hS hd)).1
    have hq1 : q ∣ 1 := hcop.symm.dvd_of_dvd_mul_left (by simpa using hqX)
    exact absurd (Nat.le_of_dvd (by omega) hq1) (by omega)
  -- Step 0: base seed 82593 = 27 * 7 * 19 * 23
  obtain ⟨hb_el, hb_sum, hb_cov⟩ := seed_sound seed_base_ok
  have hA0_sub : divsBase.toFinset ⊆ (82593 : ℕ).properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hb_el d hd)
  have hA0_rat : 71007 * 82593 ≤ 82593 * (∑ d ∈ divsBase.toFinset, d) := by rw [hb_sum]
  -- Step 1: lift by 31^e31
  obtain ⟨A31, hA31_sub, hA31_rat, hA31_cov⟩ := lift_step_prime_pow (a := e31) (by omega)
    (ndvd_of_cop hA0_sub (by decide : Nat.Coprime 82593 31) (by omega))
    hA0_sub hA0_rat (by rw [hb_sum]; omega) (by rw [hb_sum]; exact hb_cov)
  have hM31_ge : 82593 * 31 ≤ 82593 * 31 ^ e31 := Nat.mul_le_mul_left 82593 h31g
  -- Step 2: lift by 59^e59
  have hcop31_59 : Nat.Coprime (82593 * 31 ^ e31) 59 :=
    (by decide : Nat.Coprime 82593 59).mul_left ((by decide : Nat.Coprime 31 59).pow_left _)
  obtain ⟨A59, hA59_sub, hA59_rat, hA59_cov⟩ := lift_step_prime_pow (a := e59) (by omega)
    (ndvd_of_cop hA31_sub hcop31_59 (by omega))
    hA31_sub hA31_rat (by omega) hA31_cov
  have hM59_ge : 82593 * 31 * 59 ≤ 82593 * 31 ^ e31 * 59 ^ e59 := Nat.mul_le_mul hM31_ge h59g
  -- Step 3: lift by 19^(e19 - 1) using U19 = divs19 (134757 = 189 * 23 * 31)
  obtain ⟨h19_el, h19_sum, h19_cov⟩ := seed_sound seed_19_ok
  have h134_dvd : 134757 ∣ 82593 * 31 ^ e31 * 59 ^ e59 := by
    have h1 : 31 ∣ 31 ^ e31 := dvd_pow_self 31 (by omega)
    have h2 : 4347 ∣ 82593 := by decide
    have h3 : 4347 * 31 ∣ 82593 * 31 ^ e31 := Nat.mul_dvd_mul h2 h1
    exact dvd_mul_of_dvd_left h3 _
  obtain ⟨A19, hA19_sub, hA19_rat, hA19_2L, hA19_cov⟩ := symCov_mul_prime_pow_disjoint
    (by positivity) (by omega) h134_dvd (by decide : ¬ 19 ∣ 134757)
    h19_el h19_sum (by decide) h19_cov
    hA59_sub hA59_rat (by omega) hA59_cov (e19 - 1)
  -- Step 4: lift by 23^(e23 - 1) using U23 = divs23 (111321 = 189 * 19 * 31)
  obtain ⟨h23_el, h23_sum, h23_cov⟩ := seed_sound seed_23_ok
  have h111_dvd : 111321 ∣ 82593 * 31 ^ e31 * 59 ^ e59 * 19 ^ (e19 - 1) := by
    have h1 : 31 ∣ 31 ^ e31 := dvd_pow_self 31 (by omega)
    have h2 : 3591 ∣ 82593 := by decide
    have h3 : 3591 * 31 ∣ 82593 * 31 ^ e31 := Nat.mul_dvd_mul h2 h1
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _
  obtain ⟨AB, hAB_sub, hAB_rat, _, hAB_cov⟩ := symCov_mul_prime_pow_disjoint
    (by positivity) (by omega) h111_dvd (by decide : ¬ 23 ∣ 111321)
    h23_el h23_sum (by decide) h23_cov
    hA19_sub hA19_rat hA19_2L hA19_cov (e23 - 1)
  have hB_ident : 82593 * 31 ^ e31 * 59 ^ e59 * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) = B := by
    have h19e : 19 ^ e19 = 19 * 19 ^ (e19 - 1) := by
      conv_lhs => rw [show e19 = (e19 - 1) + 1 by omega, pow_succ']
    have h23e : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
      conv_lhs => rw [show e23 = (e23 - 1) + 1 by omega, pow_succ']
    dsimp only [B]; rw [h19e, h23e]; ring
  rw [hB_ident] at hAB_sub hAB_rat
  have cop_B : ∀ q : ℕ, q.Prime → 83 ≤ q → Nat.Coprime B q := by
    intro q hq hq83
    dsimp only [B]
    have c189 : Nat.Coprime 189 q := show Nat.Coprime (3 ^ 3 * 7) q from
      (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow_left 3).mul_left
        ((Nat.coprime_primes (by decide : Nat.Prime 7) hq).mpr (by omega))
    have c19 : Nat.Coprime (19 ^ e19) q := ((Nat.coprime_primes (by decide : Nat.Prime 19) hq).mpr (by omega)).pow_left _
    have c23 : Nat.Coprime (23 ^ e23) q := ((Nat.coprime_primes (by decide : Nat.Prime 23) hq).mpr (by omega)).pow_left _
    have c31 : Nat.Coprime (31 ^ e31) q := ((Nat.coprime_primes (by decide : Nat.Prime 31) hq).mpr (by omega)).pow_left _
    have c59 : Nat.Coprime (59 ^ e59) q := ((Nat.coprime_primes (by decide : Nat.Prime 59) hq).mpr (by omega)).pow_left _
    exact (((c189.mul_left c19).mul_left c23).mul_left c31).mul_left c59
  -- Step 5: lift by p1^a1
  obtain ⟨AM1, hAM1_sub, hAM1_rat, hAM1_cov⟩ := lift_step_prime_pow (a := a1) (by omega)
    (ndvd_of_cop hAB_sub (cop_B p1 hp1_p hp1_83) (by omega)) hAB_sub hAB_rat (by omega) hAB_cov
  have hAM1_rat' : 71007 * M1 ≤ 82593 * (∑ d ∈ AM1, d) := hAM1_rat
  -- Step 6: lift by p2^a2
  have hp2_ub : p2 ≤ 8140889 := by
    by_contra hgt
    have h2a : 8140890 ≤ p2 ^ a2 := le_trans (by omega : 8140890 ≤ p2) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
    have hlb : LIMIT ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      le_trans (by decide : LIMIT ≤ 12538195551 * 8140890 * 97 * 101)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM1_ge h2a) hp3a_ge) hp4a_ge)
    exact not_lt_of_ge hlb hn_lt
  have hcop_M1p2 : Nat.Coprime M1 p2 :=
    (cop_B p2 hp2_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp2_p).mpr (by omega)).pow_left _)
  obtain ⟨AM2, hAM2_sub, hAM2_rat, hAM2_cov⟩ := lift_step_prime_pow (a := a2) (by omega)
    (ndvd_of_cop hAM1_sub hcop_M1p2 (by omega)) hAM1_sub hAM1_rat' (by omega) hAM1_cov
  have hAM2_rat' : 71007 * M2 ≤ 82593 * (∑ d ∈ AM2, d) := hAM2_rat
  -- Step 7: lift by p3^a3
  have hp3_ub : p3 ≤ 8872654 := by
    by_contra hgt
    have h3a : 8872655 ≤ p3 ^ a3 := le_trans (by omega : 8872655 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
    have hlb : LIMIT ≤ M2 * p3 ^ a3 * p4 ^ a4 :=
      le_trans (by decide : LIMIT ≤ 1115899404039 * 8872655 * 101)
        (Nat.mul_le_mul (Nat.mul_le_mul hM2_ge h3a) hp4a_ge)
    exact not_lt_of_ge hlb hn_lt
  have hcop_M2p3 : Nat.Coprime M2 p3 :=
    ((cop_B p3 hp3_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp3_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2_p hp3_p).mpr (by omega)).pow_left _)
  obtain ⟨AM3, hAM3_sub, hAM3_rat, hAM3_cov⟩ := lift_step_prime_pow (a := a3) (by omega)
    (ndvd_of_cop hAM2_sub hcop_M2p3 (by omega)) hAM2_sub hAM2_rat' (by omega) hAM2_cov
  have hAM3_rat' : 71007 * M3 ≤ 82593 * (∑ d ∈ AM3, d) := hAM3_rat
  -- Step 8: lift by p4^a4
  have hp4_ub : p4 ≤ 9238537 := by
    by_contra hgt
    have h4a : 9238538 ≤ p4 ^ a4 := le_trans (by omega : 9238538 ≤ p4) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
    have hlb : LIMIT ≤ M3 * p4 ^ a4 :=
      le_trans (by decide : LIMIT ≤ 108242242191783 * 9238538) (Nat.mul_le_mul hM3_ge h4a)
    exact not_lt_of_ge hlb hn_lt
  have hcop_M3p4 : Nat.Coprime M3 p4 :=
    (((cop_B p4 hp4_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2_p hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp3_p hp4_p).mpr (by omega)).pow_left _)
  obtain ⟨An, hAn_sub, hAn_rat, hAn_cov⟩ := lift_step_prime_pow (a := a4) (by omega)
    (ndvd_of_cop hAM3_sub hcop_M3p4 (by omega)) hAM3_sub hAM3_rat' (by omega) hAM3_cov
  have hn_ge : 108242242191783 ≤ n := le_trans hM3_ge (Nat.le_mul_of_pos_right M3 (pow_pos (by omega) a4))
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hΔ_ge46 : 46 ≤ Δ := by dsimp only [Δ]; rw [hsum_eq]; exact hge46
  have hΔ_le : Δ ≤ (∑ d ∈ An, d) - 46 := by
    have hΔ_ub : 10 * Δ < n := by
      dsimp only [Δ]; rw [hsum_eq]; dsimp only [n, M3, M2, M1, B] at h10_lt hAb ⊢; omega
    have hAn_rat' : 71007 * n ≤ 82593 * (∑ d ∈ An, d) := hAn_rat
    omega
  obtain ⟨T, hT, hTsum⟩ := hAn_cov Δ hΔ_ge46 hΔ_le
  exact pseudoperfect_of_complement (by omega) (by rw [hsum_eq]; exact hAb)
    (Finset.Subset.trans hT hAn_sub) hTsum

/- ### Part 3: `Δ ∈ {2, 6, 14, 18}` modular exclusions, unique `p4` for `a4 ≥ 2`, and single `decide +kernel` check -/

private def badGt18 (s : ℕ) : Bool :=
  s % 19 == 0 || s % 23 == 0 || s % 31 == 0 || s % 59 == 0

private def badMode (mode s : ℕ) : Bool :=
  if mode == 14 then s % 3 == 0 else s % 27 == 0 || s % 7 == 0

private lemma dvd_delta_of_dvd {n s Δ q : ℕ}
    (hDelta : s = 2 * n + Δ) (hqn : q ∣ n) (hqs : q ∣ s) : q ∣ Δ :=
  (Nat.dvd_add_right (dvd_mul_of_dvd_right hqn 2)).mp (hDelta ▸ hqs)

private lemma not_badGt18_of_dvd_sigma {n s x Δ : ℕ}
    (hDelta : s = 2 * n + Δ) (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (h19 : 19 ∣ n) (h23 : 23 ∣ n) (h31 : 31 ∣ n) (h59 : 59 ∣ n)
    (hx : x ∣ s) : badGt18 x = false := by
  by_contra h
  have ht : badGt18 x = true := by cases hb : badGt18 x <;> simp_all
  simp only [badGt18, Bool.or_eq_true, beq_iff_eq, or_assoc] at ht
  rcases ht with h1 | h2 | h3 | h4
  · have hd := dvd_delta_of_dvd hDelta h19 (dvd_trans (Nat.dvd_of_mod_eq_zero h1) hx)
    rcases hΔ with rfl | rfl | rfl | rfl <;> exact absurd hd (by decide)
  · have hd := dvd_delta_of_dvd hDelta h23 (dvd_trans (Nat.dvd_of_mod_eq_zero h2) hx)
    rcases hΔ with rfl | rfl | rfl | rfl <;> exact absurd hd (by decide)
  · have hd := dvd_delta_of_dvd hDelta h31 (dvd_trans (Nat.dvd_of_mod_eq_zero h3) hx)
    rcases hΔ with rfl | rfl | rfl | rfl <;> exact absurd hd (by decide)
  · have hd := dvd_delta_of_dvd hDelta h59 (dvd_trans (Nat.dvd_of_mod_eq_zero h4) hx)
    rcases hΔ with rfl | rfl | rfl | rfl <;> exact absurd hd (by decide)

private def ModeMatch (mode Δ : ℕ) : Prop :=
  (mode = 14 ∧ Δ = 14) ∨ (mode = 18 ∧ Δ = 18) ∨ (mode = 618 ∧ (Δ = 6 ∨ Δ = 18))

private lemma not_badMode_of_dvd_sigma {n s x mode Δ : ℕ}
    (hDelta : s = 2 * n + Δ) (hm : ModeMatch mode Δ)
    (h27 : 27 ∣ n) (h7 : 7 ∣ n) (hx : x ∣ s) : badMode mode x = false := by
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 27) h27
  by_contra h
  have ht : badMode mode x = true := by cases hb : badMode mode x <;> simp_all
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h618⟩
  · simp only [badMode, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at ht
    exact absurd (dvd_delta_of_dvd hDelta h3 (dvd_trans (Nat.dvd_of_mod_eq_zero ht) hx)) (by decide)
  · simp only [badMode, show (18 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with h27x | h7x
    · exact absurd (dvd_delta_of_dvd hDelta h27 (dvd_trans (Nat.dvd_of_mod_eq_zero h27x) hx)) (by decide)
    · exact absurd (dvd_delta_of_dvd hDelta h7 (dvd_trans (Nat.dvd_of_mod_eq_zero h7x) hx)) (by decide)
  · simp only [badMode, show (618 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with h27x | h7x
    · have hd := dvd_delta_of_dvd hDelta h27 (dvd_trans (Nat.dvd_of_mod_eq_zero h27x) hx)
      rcases h618 with rfl | rfl <;> exact absurd hd (by decide)
    · have hd := dvd_delta_of_dvd hDelta h7 (dvd_trans (Nat.dvd_of_mod_eq_zero h7x) hx)
      rcases h618 with rfl | rfl <;> exact absurd hd (by decide)

private def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallOddPrimes.any (fun p => n != p && n % p == 0)

private lemma prime_hasSmallDiv_false {p : ℕ} (hp : p.Prime) : hasSmallDiv p = false := by
  by_contra h
  have ht : hasSmallDiv p = true := by cases hb : hasSmallDiv p <;> simp_all
  simp only [hasSmallDiv, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ht
  obtain ⟨q, hq_mem, hne, hmod⟩ := ht
  have hqp : q.Prime := by
    have hall : smallOddPrimes.all (fun x => decide x.Prime) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall q hq_mem)
  exact hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (Nat.dvd_of_mod_eq_zero hmod)).symm

private def checkOddCover : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, cur, ps =>
    if hasSmallDiv cur then checkOddCover n (cur + 2) ps
    else match ps with
      | [] => false
      | p :: rest => (cur == p) && checkOddCover n (cur + 2) rest

private lemma mem_of_checkOddCover :
    ∀ {n cur : ℕ} {ps : List ℕ},
      checkOddCover n cur ps = true →
      ∀ {k : ℕ}, k < n →
        hasSmallDiv (cur + 2 * k) = false →
        cur + 2 * k ∈ ps
  | 0, _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, cur, ps, hck, k, hk, hnd => by
    unfold checkOddCover at hck
    by_cases hskip : hasSmallDiv cur = true
    · simp only [hskip, ↓reduceIte] at hck
      cases k with
      | zero => simp only [Nat.mul_zero, Nat.add_zero] at hnd; rw [hnd] at hskip; cases hskip
      | succ k' =>
        have heq : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by omega
        rw [heq] at hnd ⊢
        exact mem_of_checkOddCover hck (by omega) hnd
    · have hf : hasSmallDiv cur = false := by cases hb : hasSmallDiv cur <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hck
      cases ps with
      | nil => simp at hck
      | cons p rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hck
        rcases hck with ⟨rfl, hrest⟩
        cases k with
        | zero => simp
        | succ k' =>
          have heq : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by omega
          rw [heq] at hnd ⊢
          exact List.mem_cons_of_mem _ (mem_of_checkOddCover hrest (by omega) hnd)

private lemma mem_bucket_of_bounds {n lo hi p : ℕ} {ps : List ℕ}
    (hcov : checkOddCover n lo ps = true)
    (hp_odd : Odd p) (hp_nd : hasSmallDiv p = false)
    (hlo_odd : lo % 2 = 1) (hn_eq : lo + 2 * n = hi + 2)
    (hlo : lo ≤ p) (hhi : p ≤ hi) :
    p ∈ ps := by
  rcases hp_odd with ⟨m, rfl⟩
  set k := (2 * m + 1 - lo) / 2
  have hk_eq : lo + 2 * k = 2 * m + 1 := by omega
  have hk_lt : k < n := by omega
  rw [← hk_eq] at hp_nd ⊢
  exact mem_of_checkOddCover hcov hk_lt hp_nd

private def checkLoop (p : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, pw, spw => f pw spw && checkLoop p f k (pw * p) (spw + pw * p)

private lemma checkLoop_sound (p : ℕ) (f : ℕ → ℕ → Bool) :
    ∀ (k m : ℕ), checkLoop p f k (p ^ m) (sigmaPE p m) = true →
    ∀ j < k, f (p ^ (m + j)) (sigmaPE p (m + j)) = true
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, m, hck, j, hj => by
    unfold checkLoop at hck
    simp only [Bool.and_eq_true] at hck
    cases j with
    | zero => simpa using hck.1
    | succ j' =>
      have hpow : p ^ m * p = p ^ (m + 1) := by rw [pow_succ]
      have hsig : sigmaPE p m + p ^ (m + 1) = sigmaPE p (m + 1) := rfl
      rw [hpow, hsig] at hck
      have ih := checkLoop_sound p f k (m + 1) hck.2 j' (by omega)
      have heq : m + 1 + j' = m + (j' + 1) := by omega
      rwa [heq] at ih

private lemma unique_p4_of_ge2 {M3 sM3 p4 a4 Δ : ℕ}
    (hp4_pos : 0 < p4) (ha4 : 2 ≤ a4) (hM3_def : sM3 < 2 * M3)
    (hM3p4_def : sM3 * (p4 + 1) < 2 * (M3 * p4))
    (hDelta : sM3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + Δ) :
    p4 = sM3 / (2 * M3 - sM3) + 1 := by
  set D := 2 * M3 - sM3
  have hD_pos : 0 < D := by omega
  have hD_lt : sM3 < D * p4 := by
    have hmul : D * p4 + sM3 * p4 = 2 * (M3 * p4) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def), mul_assoc]
    have hexp : sM3 * (p4 + 1) = sM3 * p4 + sM3 := by ring
    rw [hexp] at hM3p4_def; omega
  have hdiv_le : D * (sM3 / D) ≤ sM3 := Nat.mul_div_le sM3 D
  have hdiv_lt : sM3 < D * (sM3 / D + 1) := by
    have h1 := Nat.div_add_mod sM3 D
    have h2 := Nat.mod_lt sM3 hD_pos
    rw [mul_add, mul_one]; omega
  have hge : sM3 / D + 1 ≤ p4 := by
    by_contra hlt
    have : p4 ≤ sM3 / D := by omega
    have : D * p4 ≤ D * (sM3 / D) := Nat.mul_le_mul_left D this
    omega
  have hle : p4 ≤ sM3 / D + 1 := by
    by_contra hgt
    have h2 : sM3 / D + 2 ≤ p4 := by omega
    have h3 : D * (sM3 / D + 1) + D ≤ D * p4 := by
      have := Nat.mul_le_mul_left D h2
      have heq : D * (sM3 / D + 2) = D * (sM3 / D + 1) + D := by ring
      omega
    have hstep : sM3 + D < D * p4 := by omega
    have hind : ∀ k : ℕ, sM3 * sigmaPE p4 k + D < D * p4 ^ (k + 1) := by
      intro k
      induction k with
      | zero => simpa [sigmaPE_zero] using hstep
      | succ j ih =>
        have h1 : sM3 * sigmaPE p4 (j + 1) + D + D * p4 =
            (sM3 + D) + p4 * (sM3 * sigmaPE p4 j + D) := by
          rw [sigmaPE_succ_eq]; ring
        have h2' : p4 * (sM3 * sigmaPE p4 j + D) < p4 * (D * p4 ^ (j + 1)) :=
          Nat.mul_lt_mul_of_pos_left ih hp4_pos
        have h3' : D * p4 ^ (j + 1 + 1) = p4 * (D * p4 ^ (j + 1)) := by
          rw [pow_succ']; ring
        omega
    have hbound := hind (a4 - 1)
    have hsub : a4 - 1 + 1 = a4 := by omega
    rw [hsub] at hbound
    have hsig_split : sigmaPE p4 a4 = sigmaPE p4 (a4 - 1) + p4 ^ a4 := by
      conv_lhs => rw [← hsub]
      change sigmaPE p4 (a4 - 1) + p4 ^ (a4 - 1 + 1) = sigmaPE p4 (a4 - 1) + p4 ^ a4
      rw [hsub]
    have hmul_a4 : D * p4 ^ a4 + sM3 * p4 ^ a4 = 2 * (M3 * p4 ^ a4) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def), mul_assoc]
    rw [hsig_split, mul_add] at hDelta
    omega
  omega

private def checkM3 (mode M3 sM3 p3 : ℕ) : Bool :=
  if LIMIT ≤ M3 * (p3 + 2) then true
  else if 2 * M3 ≤ sM3 then true
  else if badMode mode sM3 then true
  else if sM3 * (p3 + 2) ≤ 2 * M3 * (p3 + 1) then true
  else
    let D := 2 * M3 - sM3
    let chk1 (Δ : ℕ) : Bool :=
      (sM3 - Δ) % D != 0 || ((sM3 - Δ) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - Δ) / D))
    let a1ok :=
      if mode == 14 then chk1 14
      else if mode == 18 then chk1 18
      else (sM3 % 9 == 0 || chk1 6) && chk1 18
    let p4 := sM3 / D + 1
    let chkGe2 (a4 : ℕ) : Bool :=
      let pw := p4 ^ a4
      if p4 < p3 + 2 then true
      else if LIMIT ≤ M3 * pw then true
      else
        let lhs := sM3 * sigmaPE p4 a4
        let rhs := 2 * M3 * pw
        if mode == 14 then lhs != rhs + 14
        else if mode == 18 then lhs != rhs + 18
        else (sM3 % 9 == 0 || lhs != rhs + 6) && lhs != rhs + 18
    a1ok && chkGe2 2 && chkGe2 3

private lemma checkM3_sound {mode M3 sM3 p3 p4 a4 Δ : ℕ}
    (hck : checkM3 mode M3 sM3 p3 = true)
    (hm : ModeMatch mode Δ)
    (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4) (ha4_le : a4 ≤ 3)
    (hsM3_gt18 : 18 < sM3)
    (hn_lt : M3 * p4 ^ a4 < LIMIT) (hM3_def : sM3 < 2 * M3)
    (hM3p4_def : 2 ≤ a4 → sM3 * (p4 + 1) < 2 * (M3 * p4))
    (h27_dvd : 27 ∣ M3) (h7_dvd : 7 ∣ M3)
    (hDelta : sM3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + Δ) :
    False := by
  have hΔ_pos : 0 < Δ := by
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
  have hp4a_ge : p3 + 2 ≤ p4 ^ a4 := le_trans hp34 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hnot1 : ¬ (LIMIT ≤ M3 * (p3 + 2)) := not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left M3 hp4a_ge) hn_lt)
  have hnot2 : ¬ (2 * M3 ≤ sM3) := not_le.mpr hM3_def
  have hnbm : badMode mode sM3 = false :=
    not_badMode_of_dvd_sigma hDelta hm (dvd_mul_of_dvd_left h27_dvd _) (dvd_mul_of_dvd_left h7_dvd _) (dvd_mul_right _ _)
  have hAb : 2 * (M3 * p4 ^ a4) < sM3 * sigmaPE p4 a4 := by omega
  have hnot3 : ¬ (sM3 * (p3 + 2) ≤ 2 * M3 * (p3 + 1)) := by
    have hsub := sigmaPE_mul_sub_le_of_le (b := p3 + 2) (by omega) hp34 a4
    have heq : p3 + 2 - 1 = p3 + 1 := by omega
    rw [heq] at hsub
    have hfin : (2 * M3 * (p3 + 1)) * p4 ^ a4 < (sM3 * (p3 + 2)) * p4 ^ a4 := by
      calc (2 * M3 * (p3 + 1)) * p4 ^ a4 = (p3 + 1) * (2 * (M3 * p4 ^ a4)) := by ring
        _ < (p3 + 1) * (sM3 * sigmaPE p4 a4) := Nat.mul_lt_mul_of_pos_left hAb (by omega)
        _ = sM3 * ((p3 + 1) * sigmaPE p4 a4) := by ring
        _ < sM3 * ((p3 + 2) * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hsub (by omega)
        _ = (sM3 * (p3 + 2)) * p4 ^ a4 := by ring
    exact not_le.mpr (Nat.lt_of_mul_lt_mul_right hfin)
  set D := 2 * M3 - sM3
  have hD_pos : 0 < D := by omega
  have hnot9_of6 : Δ = 6 → (sM3 % 9 == 0) = false := by
    intro h6; subst h6
    by_contra h
    have ht : sM3 % 9 = 0 := by cases hb : (sM3 % 9 == 0) <;> simp_all
    have h9n : 9 ∣ M3 * p4 ^ a4 := dvd_mul_of_dvd_left (dvd_trans (by decide : 9 ∣ 27) h27_dvd) _
    have h9s : 9 ∣ sM3 * sigmaPE p4 a4 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ht) _
    exact absurd (dvd_delta_of_dvd hDelta h9n h9s) (by decide)
  unfold checkM3 at hck
  simp only [hnot1, hnot2, hnbm, Bool.false_eq_true, hnot3, ↓reduceIte] at hck
  change (((if mode == 14 then
        ((sM3 - 14) % D != 0 || ((sM3 - 14) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - 14) / D)))
      else if mode == 18 then
        ((sM3 - 18) % D != 0 || ((sM3 - 18) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - 18) / D)))
      else (sM3 % 9 == 0 || ((sM3 - 6) % D != 0 || ((sM3 - 6) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - 6) / D)))) &&
        ((sM3 - 18) % D != 0 || ((sM3 - 18) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - 18) / D)))) &&
    (if sM3 / D + 1 < p3 + 2 then true
      else if LIMIT ≤ M3 * (sM3 / D + 1) ^ 2 then true
      else if mode == 14 then sM3 * sigmaPE (sM3 / D + 1) 2 != 2 * M3 * (sM3 / D + 1) ^ 2 + 14
      else if mode == 18 then sM3 * sigmaPE (sM3 / D + 1) 2 != 2 * M3 * (sM3 / D + 1) ^ 2 + 18
      else (sM3 % 9 == 0 || sM3 * sigmaPE (sM3 / D + 1) 2 != 2 * M3 * (sM3 / D + 1) ^ 2 + 6) &&
        sM3 * sigmaPE (sM3 / D + 1) 2 != 2 * M3 * (sM3 / D + 1) ^ 2 + 18)) &&
    (if sM3 / D + 1 < p3 + 2 then true
      else if LIMIT ≤ M3 * (sM3 / D + 1) ^ 3 then true
      else if mode == 14 then sM3 * sigmaPE (sM3 / D + 1) 3 != 2 * M3 * (sM3 / D + 1) ^ 3 + 14
      else if mode == 18 then sM3 * sigmaPE (sM3 / D + 1) 3 != 2 * M3 * (sM3 / D + 1) ^ 3 + 18
      else (sM3 % 9 == 0 || sM3 * sigmaPE (sM3 / D + 1) 3 != 2 * M3 * (sM3 / D + 1) ^ 3 + 6) &&
        sM3 * sigmaPE (sM3 / D + 1) 3 != 2 * M3 * (sM3 / D + 1) ^ 3 + 18)) = true at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨ha1_ck, ha2_ck⟩, ha3_ck⟩
  have ha4_cases : a4 = 1 ∨ a4 = 2 ∨ a4 = 3 := by omega
  rcases ha4_cases with rfl | rfl | rfl
  · -- a4 = 1
    rw [sigmaPE_one, pow_one] at hDelta
    have hD_eq : D * p4 = sM3 - Δ := by
      have hmul : D * p4 + sM3 * p4 = 2 * (M3 * p4) := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def), mul_assoc]
      have hexp : sM3 * (1 + p4) = sM3 * p4 + sM3 := by ring
      rw [hexp] at hDelta; omega
    have hmod : (sM3 - Δ) % D = 0 := by rw [← hD_eq, Nat.mul_mod_right]
    have hdiv : (sM3 - Δ) / D = p4 := by rw [← hD_eq, Nat.mul_div_right _ hD_pos]
    have hn_lt1 : M3 * p4 < LIMIT := by simpa [pow_one] using hn_lt
    have kill1 : ((sM3 - Δ) % D != 0 || ((sM3 - Δ) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - Δ) / D))) = true → False := by
      intro h
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      rcases h with hne | hlt | hlim
      · exact hne hmod
      · rw [hdiv] at hlt; omega
      · rw [hdiv] at hlim; exact not_lt_of_ge hlim hn_lt1
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp only [beq_self_eq_true, ↓reduceIte] at ha1_ck; exact kill1 ha1_ck
    · simp only [show (18 == 14) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ha1_ck
      exact kill1 ha1_ck
    · simp only [show (618 == 14) = false by decide, show (618 == 18) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hnot9_of6 rfl, Bool.false_or] at ha1_ck
      exact kill1 ha1_ck.1
    · simp only [show (618 == 14) = false by decide, show (618 == 18) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ha1_ck
      exact kill1 ha1_ck.2
  · -- a4 = 2
    have hp4_eq : p4 = sM3 / D + 1 := unique_p4_of_ge2 (by omega) (by omega) hM3_def (hM3p4_def (by omega)) hDelta
    rw [← hp4_eq] at ha2_ck
    have hnot4 : ¬ (p4 < p3 + 2) := not_lt.mpr hp34
    have hnot5 : ¬ (LIMIT ≤ M3 * p4 ^ 2) := not_le.mpr hn_lt
    simp only [hnot4, hnot5, ↓reduceIte] at ha2_ck
    have hDelta' : sM3 * sigmaPE p4 2 = 2 * M3 * p4 ^ 2 + Δ := by rw [mul_assoc 2 M3 (p4 ^ 2)]; exact hDelta
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp only [beq_self_eq_true, ↓reduceIte, bne_iff_ne] at ha2_ck; exact ha2_ck hDelta'
    · simp only [show (18 == 14) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at ha2_ck
      exact ha2_ck hDelta'
    · simp only [show (618 == 14) = false by decide, show (618 == 18) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hnot9_of6 rfl, Bool.false_or, bne_iff_ne] at ha2_ck
      exact ha2_ck.1 hDelta'
    · simp only [show (618 == 14) = false by decide, show (618 == 18) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at ha2_ck
      exact ha2_ck.2 hDelta'
  · -- a4 = 3
    have hp4_eq : p4 = sM3 / D + 1 := unique_p4_of_ge2 (by omega) (by omega) hM3_def (hM3p4_def (by omega)) hDelta
    rw [← hp4_eq] at ha3_ck
    have hnot4 : ¬ (p4 < p3 + 2) := not_lt.mpr hp34
    have hnot5 : ¬ (LIMIT ≤ M3 * p4 ^ 3) := not_le.mpr hn_lt
    simp only [hnot4, hnot5, ↓reduceIte] at ha3_ck
    have hDelta' : sM3 * sigmaPE p4 3 = 2 * M3 * p4 ^ 3 + Δ := by rw [mul_assoc 2 M3 (p4 ^ 3)]; exact hDelta
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp only [beq_self_eq_true, ↓reduceIte, bne_iff_ne] at ha3_ck; exact ha3_ck hDelta'
    · simp only [show (18 == 14) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at ha3_ck
      exact ha3_ck hDelta'
    · simp only [show (618 == 14) = false by decide, show (618 == 18) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hnot9_of6 rfl, Bool.false_or, bne_iff_ne] at ha3_ck
      exact ha3_ck.1 hDelta'
    · simp only [show (618 == 14) = false by decide, show (618 == 18) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at ha3_ck
      exact ha3_ck.2 hDelta'

private def L1 : List ℕ :=
[
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181
]
private def L2 : List ℕ :=
[
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
  163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
  239, 241, 251, 257
]
private def L3 : List ℕ :=
[
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
  331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
  677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761
]

private lemma L1_cov : checkOddCover 52 83 L1 = true := by decide +kernel
private lemma L2_cov : checkOddCover 85 89 L2 = true := by decide +kernel
private lemma L3_cov : checkOddCover 336 97 L3 = true := by decide +kernel

private def checkB (mode B sB : ℕ) : Bool :=
  (decide (LIMIT ≤ B * 187 * 189 * 191 * 193) || decide (sB * 187 * 189 * 191 * 193 ≤ 2 * B * 186 * 188 * 190 * 192)) &&
  L1.all (fun p1 =>
    if LIMIT ≤ B * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else if sB * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * B * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
    else checkLoop p1 (fun pw1 spw1 =>
      let M1 := B * pw1
      let sM1 := sB * spw1
      if LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
      else if 2 * M1 ≤ sM1 then true
      else if badGt18 spw1 || badMode mode sM1 then true
      else if sM1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M1 * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
      else
        (decide (LIMIT ≤ M1 * 259 * 261 * 263) || decide (sM1 * 259 * 261 * 263 ≤ 2 * M1 * 258 * 260 * 262)) &&
        L2.all (fun p2 =>
          if p2 < p1 + 2 then true
          else if LIMIT ≤ M1 * p2 * (p2 + 2) * (p2 + 4) then true
          else if sM1 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * M1 * (p2 - 1) * (p2 + 1) * (p2 + 3) then true
          else checkLoop p2 (fun pw2 spw2 =>
            let M2 := M1 * pw2
            let sM2 := sM1 * spw2
            if LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) then true
            else if 2 * M2 ≤ sM2 then true
            else if badGt18 spw2 || badMode mode sM2 then true
            else if sM2 * (p2 + 2) * (p2 + 4) ≤ 2 * M2 * (p2 + 1) * (p2 + 3) then true
            else
              (decide (LIMIT ≤ M2 * 769 * 771) || decide (sM2 * 769 * 771 ≤ 2 * M2 * 768 * 770)) &&
              L3.all (fun p3 =>
                if p3 < p2 + 2 then true
                else if LIMIT ≤ M2 * p3 * (p3 + 2) then true
                else if sM2 * p3 * (p3 + 2) ≤ 2 * M2 * (p3 - 1) * (p3 + 1) then true
                else checkLoop p3 (fun pw3 spw3 =>
                  if badGt18 spw3 then true
                  else checkM3 mode (M2 * pw3) (sM2 * spw3) p3) 3 p3 (1 + p3)))
            3 p2 (1 + p2)))
      3 p1 (1 + p1))

private lemma checkB_sound {mode B sB p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (hck : checkB mode B sB = true)
    (hm : ModeMatch mode Δ)
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1) (ha1_le : a1 ≤ 3)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime) (hp2_odd : Odd p2) (ha2 : 1 ≤ a2) (ha2_le : a2 ≤ 3)
    (hp23 : p2 + 2 ≤ p3) (hp3_97 : 97 ≤ p3) (hp3_p : p3.Prime) (hp3_odd : Odd p3) (ha3 : 1 ≤ a3) (ha3_le : a3 ≤ 3)
    (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4) (ha4_le : a4 ≤ 3)
    (hsB_gt18 : 18 < sB)
    (hn_lt : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1))
    (hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2))
    (hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM3p4_def : 2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4))
    (h27_dvd : 27 ∣ B) (h7_dvd : 7 ∣ B)
    (hnb1 : badGt18 (sigmaPE p1 a1) = false)
    (hnb2 : badGt18 (sigmaPE p2 a2) = false)
    (hnb3 : badGt18 (sigmaPE p3 a3) = false)
    (hDelta : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ) :
    False := by
  have hΔ_pos : 0 < Δ := by rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
  have hAb : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by omega
  have hp1_nd : hasSmallDiv p1 = false := prime_hasSmallDiv_false hp1_p
  have hp2_nd : hasSmallDiv p2 = false := prime_hasSmallDiv_false hp2_p
  have hp3_nd : hasSmallDiv p3 = false := prime_hasSmallDiv_false hp3_p
  have hp1a_p1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
  have hp2a_p2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a_p3 : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a_p4 : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  -- Unpack outer checkB
  unfold checkB at hck
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  rcases hck with ⟨hcap1, hall1⟩
  have hp1_le : p1 ≤ 185 := by
    by_contra hgt
    rcases hp1_odd with ⟨m, hm⟩
    have hlo : 187 ≤ p1 := by omega
    rcases hcap1 with hlim | hab
    · have c1 : 187 ≤ p1 ^ a1 := le_trans hlo hp1a_p1
      have c2 : 189 ≤ p2 ^ a2 := le_trans (by omega) hp2a_p2
      have c3 : 191 ≤ p3 ^ a3 := le_trans (by omega) hp3a_p3
      have c4 : 193 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B c1) c2) c3) c4) hn_lt)
    · have hstr := abund_lo_strict4 (lo := 187) (by omega) hlo hp12 hp23 hp34 (by omega) hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h1 := hall1 p1 (mem_bucket_of_bounds L1_cov hp1_odd hp1_nd (by decide) (by decide) hp1_83 hp1_le)
  have hnot_1lim : ¬ (LIMIT ≤ B * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1a_p1)
      (le_trans hp12 hp2a_p2)) (le_trans (by omega) hp3a_p3)) (le_trans (by omega) hp4a_p4)) hn_lt)
  have hnot_1ab : ¬ (sB * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * B * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5)) :=
    not_le.mpr (abund_lo_strict4 (lo := p1) (by omega) (le_refl p1) hp12 hp23 hp34 (by omega) hAb)
  simp only [hnot_1lim, hnot_1ab, ↓reduceIte] at h1
  have hloop1 := checkLoop_sound p1 _ 3 1 (by rwa [pow_one, sigmaPE_one]) (a1 - 1) (by omega)
  rw [show 1 + (a1 - 1) = a1 by omega] at hloop1
  set M1 := B * p1 ^ a1
  set sM1 := sB * sigmaPE p1 a1
  have hsM1_gt18 : 18 < sM1 := lt_of_lt_of_le hsB_gt18 (Nat.le_mul_of_pos_right sB (sigmaPE_pos p1 a1))
  have hnot_m1_lim : ¬ (LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1
      (le_trans hp12 hp2a_p2)) (le_trans (by omega) hp3a_p3)) (le_trans (by omega) hp4a_p4)) hn_lt)
  have hnot_m1_def : ¬ (2 * M1 ≤ sM1) := not_le.mpr hM1_def
  have hnbm1 : badMode mode sM1 = false :=
    not_badMode_of_dvd_sigma hDelta hm
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27_dvd _) _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7_dvd _) _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
  have hnot_m1_ab : ¬ (sM1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M1 * (p1 + 1) * (p1 + 3) * (p1 + 5)) := by
    have hstr := abund_lo_strict3 (lo := p1 + 2) (by omega) hp12 hp23 hp34 (by omega) hAb
    have e1 : p1 + 2 - 1 = p1 + 1 := by omega
    have e2 : p1 + 2 + 1 = p1 + 3 := by omega
    have e3 : p1 + 2 + 2 = p1 + 4 := by omega
    have e4 : p1 + 2 + 3 = p1 + 5 := by omega
    have e5 : p1 + 2 + 4 = p1 + 6 := by omega
    rw [e1, e2, e3, e4, e5] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m1_lim, hnot_m1_def, hnb1, hnbm1, Bool.false_eq_true, or_self, hnot_m1_ab,
    ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hloop1
  rcases hloop1 with ⟨hcap2, hall2⟩
  have hp2_le : p2 ≤ 257 := by
    by_contra hgt
    rcases hp2_odd with ⟨m, hm⟩
    have hlo : 259 ≤ p2 := by omega
    rcases hcap2 with hlim | hab
    · have c2 : 259 ≤ p2 ^ a2 := le_trans hlo hp2a_p2
      have c3 : 261 ≤ p3 ^ a3 := le_trans (by omega) hp3a_p3
      have c4 : 263 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 c2) c3) c4) hn_lt)
    · have hstr := abund_lo_strict3 (lo := 259) (by omega) hlo hp23 hp34 (by omega) hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h2 := hall2 p2 (mem_bucket_of_bounds L2_cov hp2_odd hp2_nd (by decide) (by decide) hp2_89 hp2_le)
  have hnot_lt2 : ¬ (p2 < p1 + 2) := not_lt.mpr hp12
  have hnot_2lim : ¬ (LIMIT ≤ M1 * p2 * (p2 + 2) * (p2 + 4)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2a_p2)
      (le_trans hp23 hp3a_p3)) (le_trans (by omega) hp4a_p4)) hn_lt)
  have hnot_2ab : ¬ (sM1 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * M1 * (p2 - 1) * (p2 + 1) * (p2 + 3)) :=
    not_le.mpr (abund_lo_strict3 (lo := p2) (by omega) (le_refl p2) hp23 hp34 (by omega) hAb)
  simp only [hnot_lt2, hnot_2lim, hnot_2ab, ↓reduceIte] at h2
  have hloop2 := checkLoop_sound p2 _ 3 1 (by rwa [pow_one, sigmaPE_one]) (a2 - 1) (by omega)
  rw [show 1 + (a2 - 1) = a2 by omega] at hloop2
  set M2 := M1 * p2 ^ a2
  set sM2 := sM1 * sigmaPE p2 a2
  have hsM2_gt18 : 18 < sM2 := lt_of_lt_of_le hsM1_gt18 (Nat.le_mul_of_pos_right sM1 (sigmaPE_pos p2 a2))
  have hnot_m2_lim : ¬ (LIMIT ≤ M2 * (p2 + 2) * (p2 + 4)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2
      (le_trans hp23 hp3a_p3)) (le_trans (by omega) hp4a_p4)) hn_lt)
  have hnot_m2_def : ¬ (2 * M2 ≤ sM2) := not_le.mpr hM2_def
  have hnbm2 : badMode mode sM2 = false :=
    not_badMode_of_dvd_sigma hDelta hm
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27_dvd _) _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7_dvd _) _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)
  have hnot_m2_ab : ¬ (sM2 * (p2 + 2) * (p2 + 4) ≤ 2 * M2 * (p2 + 1) * (p2 + 3)) := by
    have hstr := abund_lo_strict2 (lo := p2 + 2) (by omega) hp23 hp34 (by omega) hAb
    have e1 : p2 + 2 - 1 = p2 + 1 := by omega
    have e2 : p2 + 2 + 1 = p2 + 3 := by omega
    have e3 : p2 + 2 + 2 = p2 + 4 := by omega
    rw [e1, e2, e3] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m2_lim, hnot_m2_def, hnb2, hnbm2, Bool.false_eq_true, or_self, hnot_m2_ab,
    ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hloop2
  rcases hloop2 with ⟨hcap3, hall3⟩
  have hp3_le : p3 ≤ 767 := by
    by_contra hgt
    rcases hp3_odd with ⟨m, hm⟩
    have hlo : 769 ≤ p3 := by omega
    rcases hcap3 with hlim | hab
    · have c3 : 769 ≤ p3 ^ a3 := le_trans hlo hp3a_p3
      have c4 : 771 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2 c3) c4) hn_lt)
    · have hstr := abund_lo_strict2 (lo := 769) (by omega) hlo hp34 (by omega) hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h3 := hall3 p3 (mem_bucket_of_bounds L3_cov hp3_odd hp3_nd (by decide) (by decide) hp3_97 hp3_le)
  have hnot_lt3 : ¬ (p3 < p2 + 2) := not_lt.mpr hp23
  have hnot_3lim : ¬ (LIMIT ≤ M2 * p3 * (p3 + 2)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2 hp3a_p3) (le_trans hp34 hp4a_p4)) hn_lt)
  have hnot_3ab : ¬ (sM2 * p3 * (p3 + 2) ≤ 2 * M2 * (p3 - 1) * (p3 + 1)) :=
    not_le.mpr (abund_lo_strict2 (lo := p3) (by omega) (le_refl p3) hp34 (by omega) hAb)
  simp only [hnot_lt3, hnot_3lim, hnot_3ab, ↓reduceIte] at h3
  have hloop3 := checkLoop_sound p3 _ 3 1 (by rwa [pow_one, sigmaPE_one]) (a3 - 1) (by omega)
  rw [show 1 + (a3 - 1) = a3 by omega] at hloop3
  simp only [hnb3, Bool.false_eq_true, ↓reduceIte] at hloop3
  have hsM3_gt18 : 18 < sM2 * sigmaPE p3 a3 :=
    lt_of_lt_of_le hsM2_gt18 (Nat.le_mul_of_pos_right sM2 (sigmaPE_pos p3 a3))
  exact checkM3_sound hloop3 hm hp34 ha4 ha4_le hsM3_gt18 hn_lt hM3_def hM3p4_def
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27_dvd _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7_dvd _) _) _)
    hDelta

private def checkPrefix (e19 e23 e31 e59 : ℕ) : Bool :=
  let B := 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59
  let sB := 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59
  if LIMIT ≤ B * 83 * 89 * 97 * 101 then true
  else if 2 * B ≤ sB then true
  else if badGt18 sB then true
  else if sB % 27 == 0 then true
  else if sB % 7 == 0 then
    if sB % 3 == 0 then true
    else checkB 14 B sB
  else if sB % 9 == 0 then checkB 18 B sB
  else if sB % 3 == 0 then checkB 618 B sB
  else false

private lemma all_prefixes_ok :
    ([1, 2, 3, 4].all fun e19 =>
     [1, 2, 3, 4].all fun e23 =>
     [1, 2, 3, 4].all fun e31 =>
     [1, 2, 3].all fun e59 => checkPrefix e19 e23 e31 e59) = true := by decide +kernel

private lemma eq_1_4 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 4) : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
private lemma eq_1_3 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 3) : x = 1 ∨ x = 2 ∨ x = 3 := by omega

private lemma close_bad_delta {e19 e23 e31 e59 p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he59 : 1 ≤ e59)
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime) (hp2_odd : Odd p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_97 : 97 ≤ p3) (hp3_p : p3.Prime) (hp3_odd : Odd p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_101 : 101 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_lt : 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hB_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59))
    (hM1_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1))
    (hM2_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2))
    (hM3_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM3p4_def : 2 ≤ a4 → 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4))
    (hDelta : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) :
    False := by
  have h19g : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 19) he19
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 23) he23
  have h31g : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 31) he31
  have h59g : 59 ≤ 59 ^ e59 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 59) he59
  have hp1g : 83 ≤ p1 ^ a1 := le_trans hp1_83 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 89 ≤ p2 ^ a2 := le_trans hp2_89 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 97 ≤ p3 ^ a3 := le_trans hp3_97 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 101 ≤ p4 ^ a4 := le_trans hp4_101 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  set B := 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59
  set sB := 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59
  have hB_ge : 151062597 ≤ B :=
    le_trans (by decide : 151062597 ≤ 189 * 19 * 23 * 31 * 59)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19g) h23g) h31g) h59g)
  -- Unconditional exponent caps
  have he19_le : e19 ≤ 4 := by
    by_contra hgt
    have hpow : 19 ^ 5 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 hpow) h23g) h31g) h59g) hp1g) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 189 * 19 ^ 5 * 23 * 31 * 59 * 83 * 89 * 97 * 101) h8) hn_lt
  have he23_le : e23 ≤ 4 := by
    by_contra hgt
    have hpow : 23 ^ 5 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19g) hpow) h31g) h59g) hp1g) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 189 * 19 * 23 ^ 5 * 31 * 59 * 83 * 89 * 97 * 101) h8) hn_lt
  have he31_le : e31 ≤ 4 := by
    by_contra hgt
    have hpow : 31 ^ 5 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19g) h23g) hpow) h59g) hp1g) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 189 * 19 * 23 * 31 ^ 5 * 59 * 83 * 89 * 97 * 101) h8) hn_lt
  have he59_le : e59 ≤ 3 := by
    by_contra hgt
    have hpow : 59 ^ 4 ≤ 59 ^ e59 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19g) h23g) h31g) hpow) hp1g) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 189 * 19 * 23 * 31 * 59 ^ 4 * 83 * 89 * 97 * 101) h8) hn_lt
  have ha1_le : a1 ≤ 3 := by
    by_contra hgt
    have hpow : 83 ^ 4 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a1)) (Nat.pow_le_pow_left hp1_83 a1)
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hpow) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 151062597 * 83 ^ 4 * 89 * 97 * 101) h4) hn_lt
  have ha2_le : a2 ≤ 3 := by
    by_contra hgt
    have hpow : 89 ^ 4 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a2)) (Nat.pow_le_pow_left hp2_89 a2)
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hpow) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 151062597 * 83 * 89 ^ 4 * 97 * 101) h4) hn_lt
  have ha3_le : a3 ≤ 3 := by
    by_contra hgt
    have hpow : 97 ^ 4 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a3)) (Nat.pow_le_pow_left hp3_97 a3)
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hpow) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 151062597 * 83 * 89 * 97 ^ 4 * 101) h4) hn_lt
  have ha4_le : a4 ≤ 3 := by
    by_contra hgt
    have hpow : 101 ^ 4 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a4)) (Nat.pow_le_pow_left hp4_101 a4)
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hpow
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 151062597 * 83 * 89 * 97 * 101 ^ 4) h4) hn_lt
  -- Divisibility of n by 27, 7, 19, 23, 31, 59
  have h27B : 27 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 27 ∣ 189) _) _) _) _
  have h7B : 7 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 7 ∣ 189) _) _) _) _
  have h19B : 19 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 19 (Nat.ne_of_gt he19)) _) _) _) _
  have h23B : 23 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.ne_of_gt he23)) _) _) _
  have h31B : 31 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 31 (Nat.ne_of_gt he31)) _) _
  have h59B : 59 ∣ B :=
    dvd_mul_of_dvd_right (dvd_pow_self 59 (Nat.ne_of_gt he59)) _
  have h27n : 27 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27B _) _) _) _
  have h7n : 7 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7B _) _) _) _
  have h19n : 19 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h19B _) _) _) _
  have h23n : 23 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h23B _) _) _) _
  have h31n : 31 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h31B _) _) _) _
  have h59n : 59 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h59B _) _) _) _
  have hnbB : badGt18 sB = false :=
    not_badGt18_of_dvd_sigma hDelta hΔ h19n h23n h31n h59n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  have hnb1 : badGt18 (sigmaPE p1 a1) = false :=
    not_badGt18_of_dvd_sigma hDelta hΔ h19n h23n h31n h59n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _)
  have hnb2 : badGt18 (sigmaPE p2 a2) = false :=
    not_badGt18_of_dvd_sigma hDelta hΔ h19n h23n h31n h59n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
  have hnb3 : badGt18 (sigmaPE p3 a3) = false :=
    not_badGt18_of_dvd_sigma hDelta hΔ h19n h23n h31n h59n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _)
  have hnot_lim : ¬ (LIMIT ≤ B * 83 * 89 * 97 * 101) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1g) hp2g) hp3g) hp4g) hn_lt)
  have hnot_def : ¬ (2 * B ≤ sB) := not_le.mpr hB_def
  have hnot_27 : (sB % 27 == 0) = false := by
    by_contra h
    have ht : sB % 27 = 0 := by cases hb : (sB % 27 == 0) <;> simp_all
    have hd := dvd_delta_of_dvd hDelta h27n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ht) _) _) _) _)
    rcases hΔ with rfl | rfl | rfl | rfl <;> exact absurd hd (by decide)
  have hsB_gt18 : 18 < sB := by
    have h1 : 320 ≤ 320 * sigmaPE 19 e19 := Nat.le_mul_of_pos_right 320 (sigmaPE_pos 19 e19)
    have h2 : 320 ≤ 320 * sigmaPE 19 e19 * sigmaPE 23 e23 := le_trans h1 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 23 e23))
    have h3 : 320 ≤ 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 := le_trans h2 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 31 e31))
    have h4 : 320 ≤ sB := le_trans h3 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 59 e59))
    exact lt_of_lt_of_le (by decide : 18 < 320) h4
  -- Pull checkPrefix e19 e23 e31 e59 = true from all_prefixes_ok
  have hckP : checkPrefix e19 e23 e31 e59 = true := by
    have hall := all_prefixes_ok
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hall
    exact hall e19 (eq_1_4 he19 he19_le) e23 (eq_1_4 he23 he23_le) e31 (eq_1_4 he31 he31_le) e59 (eq_1_3 he59 he59_le)
  unfold checkPrefix at hckP
  change (if LIMIT ≤ B * 83 * 89 * 97 * 101 then true
    else if 2 * B ≤ sB then true
    else if badGt18 sB = true then true
    else if (sB % 27 == 0) = true then true
    else if (sB % 7 == 0) = true then
      if (sB % 3 == 0) = true then true else checkB 14 B sB
    else if (sB % 9 == 0) = true then checkB 18 B sB
    else if (sB % 3 == 0) = true then checkB 618 B sB
    else false) = true at hckP
  simp only [hnot_lim, hnot_def, hnbB, hnot_27, Bool.false_eq_true, ↓reduceIte] at hckP
  have h3n : 3 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := dvd_trans (by decide : 3 ∣ 27) h27n
  have h9n : 9 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := dvd_trans (by decide : 9 ∣ 27) h27n
  by_cases h7s : (sB % 7 == 0) = true
  · simp only [h7s, ↓reduceIte] at hckP
    have h7s_dvd : 7 ∣ sB := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7s)
    have h7d : 7 ∣ Δ := dvd_delta_of_dvd hDelta h7n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7s_dvd _) _) _) _)
    have hΔ14 : Δ = 14 := by rcases hΔ with rfl | rfl | rfl | rfl; exact absurd h7d (by decide); exact absurd h7d (by decide); rfl; exact absurd h7d (by decide)
    by_cases h3s : (sB % 3 == 0) = true
    · have h3s_dvd : 3 ∣ sB := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3s)
      have h3d : 3 ∣ Δ := dvd_delta_of_dvd hDelta h3n
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3s_dvd _) _) _) _)
      rw [hΔ14] at h3d; exact absurd h3d (by decide)
    · simp only [h3s, ↓reduceIte] at hckP
      exact checkB_sound hckP (Or.inl ⟨rfl, hΔ14⟩) hp1_83 hp1_p hp1_odd ha1 ha1_le hp12 hp2_89 hp2_p hp2_odd ha2 ha2_le
        hp23 hp3_97 hp3_p hp3_odd ha3 ha3_le hp34 ha4 ha4_le hsB_gt18 hn_lt hM1_def hM2_def hM3_def hM3p4_def
        h27B h7B hnb1 hnb2 hnb3 hDelta
  · simp only [h7s, ↓reduceIte] at hckP
    by_cases h9s : (sB % 9 == 0) = true
    · simp only [h9s, ↓reduceIte] at hckP
      have h9s_dvd : 9 ∣ sB := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h9s)
      have h9d : 9 ∣ Δ := dvd_delta_of_dvd hDelta h9n
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9s_dvd _) _) _) _)
      have hΔ18 : Δ = 18 := by rcases hΔ with rfl | rfl | rfl | rfl; exact absurd h9d (by decide); exact absurd h9d (by decide); exact absurd h9d (by decide); rfl
      exact checkB_sound hckP (Or.inr (Or.inl ⟨rfl, hΔ18⟩)) hp1_83 hp1_p hp1_odd ha1 ha1_le hp12 hp2_89 hp2_p hp2_odd ha2 ha2_le
        hp23 hp3_97 hp3_p hp3_odd ha3 ha3_le hp34 ha4 ha4_le hsB_gt18 hn_lt hM1_def hM2_def hM3_def hM3p4_def
        h27B h7B hnb1 hnb2 hnb3 hDelta
    · simp only [h9s, ↓reduceIte] at hckP
      by_cases h3s : (sB % 3 == 0) = true
      · simp only [h3s, ↓reduceIte] at hckP
        have h3s_dvd : 3 ∣ sB := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3s)
        have h3d : 3 ∣ Δ := dvd_delta_of_dvd hDelta h3n
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3s_dvd _) _) _) _)
        have hΔ618 : Δ = 6 ∨ Δ = 18 := by
          rcases hΔ with rfl | rfl | rfl | rfl
          · exact absurd h3d (by decide)
          · exact Or.inl rfl
          · exact absurd h3d (by decide)
          · exact Or.inr rfl
        exact checkB_sound hckP (Or.inr (Or.inr ⟨rfl, hΔ618⟩)) hp1_83 hp1_p hp1_odd ha1 ha1_le hp12 hp2_89 hp2_p hp2_odd ha2 ha2_le
          hp23 hp3_97 hp3_p hp3_odd ha3 ha3_le hp34 ha4 ha4_le hsB_gt18 hn_lt hM1_def hM2_def hM3_def hM3p4_def
          h27B h7B hnb1 hnb2 hnb3 hDelta
      · simp only [h3s, ↓reduceIte] at hckP; cases hckP

/- ### Part 4: Extracting proper-divisor deficiencies and assembling `h2_proof` -/

private lemma extract_defs {e19 e23 e31 e59 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hsum_eq : ∑ d ∈ (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hPrim : ∀ d ∈ (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient) :
    (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59)) ∧
    (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1)) ∧
    (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2)) ∧
    (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) ∧
    (2 ≤ a4 → 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4)) := by
  set B := 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59
  set M1 := B * p1 ^ a1
  set M2 := M1 * p2 ^ a2
  set M3 := M2 * p3 ^ a3
  set n := M3 * p4 ^ a4
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hp1a_gt1 : 1 < p1 ^ a1 := one_lt_pow₀ (by omega) (by omega)
  have hp2a_gt1 : 1 < p2 ^ a2 := one_lt_pow₀ (by omega) (by omega)
  have hp3a_gt1 : 1 < p3 ^ a3 := one_lt_pow₀ (by omega) (by omega)
  have hp4a_gt1 : 1 < p4 ^ a4 := one_lt_pow₀ (by omega) (by omega)
  have cop_B : ∀ q : ℕ, q.Prime → 83 ≤ q → Nat.Coprime B q := by
    intro q hq hq83
    dsimp only [B]
    have c189 : Nat.Coprime 189 q := show Nat.Coprime (3 ^ 3 * 7) q from
      (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow_left 3).mul_left
        ((Nat.coprime_primes (by decide : Nat.Prime 7) hq).mpr (by omega))
    have c19 : Nat.Coprime (19 ^ e19) q := ((Nat.coprime_primes (by decide : Nat.Prime 19) hq).mpr (by omega)).pow_left _
    have c23 : Nat.Coprime (23 ^ e23) q := ((Nat.coprime_primes (by decide : Nat.Prime 23) hq).mpr (by omega)).pow_left _
    have c31 : Nat.Coprime (31 ^ e31) q := ((Nat.coprime_primes (by decide : Nat.Prime 31) hq).mpr (by omega)).pow_left _
    have c59 : Nat.Coprime (59 ^ e59) q := ((Nat.coprime_primes (by decide : Nat.Prime 59) hq).mpr (by omega)).pow_left _
    exact (((c189.mul_left c19).mul_left c23).mul_left c31).mul_left c59
  have hcop_Bp1 : Nat.Coprime B p1 := cop_B p1 hp1_p hp1_83
  have hcop_M1p2 : Nat.Coprime M1 p2 :=
    (cop_B p2 hp2_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp2_p).mpr (by omega)).pow_left _)
  have hcop_M2p3 : Nat.Coprime M2 p3 :=
    ((cop_B p3 hp3_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp3_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2_p hp3_p).mpr (by omega)).pow_left _)
  have hcop_M3p4 : Nat.Coprime M3 p4 :=
    (((cop_B p4 hp4_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2_p hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp3_p hp4_p).mpr (by omega)).pow_left _)
  have hM3_sum : ∑ d ∈ M3.divisors, d =
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hmul := sum_divisors_mul_coprime (hcop_M3p4.pow_right a4)
    rw [hsum_eq, sum_divisors_prime_pow_eq_sigmaPE hp4_p a4] at hmul
    exact Nat.eq_of_mul_eq_mul_right (sigmaPE_pos p4 a4) hmul.symm
  have hM2_sum : ∑ d ∈ M2.divisors, d =
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    have hmul := sum_divisors_mul_coprime (hcop_M2p3.pow_right a3)
    rw [hM3_sum, sum_divisors_prime_pow_eq_sigmaPE hp3_p a3] at hmul
    exact Nat.eq_of_mul_eq_mul_right (sigmaPE_pos p3 a3) hmul.symm
  have hM1_sum : ∑ d ∈ M1.divisors, d =
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 * sigmaPE p1 a1 := by
    have hmul := sum_divisors_mul_coprime (hcop_M1p2.pow_right a2)
    rw [hM2_sum, sum_divisors_prime_pow_eq_sigmaPE hp2_p a2] at hmul
    exact Nat.eq_of_mul_eq_mul_right (sigmaPE_pos p2 a2) hmul.symm
  have hB_sum : ∑ d ∈ B.divisors, d =
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 := by
    have hmul := sum_divisors_mul_coprime (hcop_Bp1.pow_right a1)
    rw [hM1_sum, sum_divisors_prime_pow_eq_sigmaPE hp1_p a1] at hmul
    exact Nat.eq_of_mul_eq_mul_right (sigmaPE_pos p1 a1) hmul.symm
  have def_to_lt : ∀ d : ℕ, 0 < d → d.Deficient → ∑ x ∈ d.divisors, x < 2 * d := by
    intro d hd hdef
    rw [Nat.Deficient] at hdef
    have hsp : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
      rw [← Nat.insert_self_properDivisors hd.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have hM1_pos : 0 < M1 := Nat.mul_pos hB_pos (by omega)
  have hM2_pos : 0 < M2 := Nat.mul_pos hM1_pos (by omega)
  have hM3_pos : 0 < M3 := Nat.mul_pos hM2_pos (by omega)
  have hB_mem : B ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, M3, M2, M1]; ring⟩, ?_⟩
    have g12 : 1 < p1 ^ a1 * p2 ^ a2 := lt_trans hp1a_gt1 (lt_mul_of_one_lt_right (by omega) hp2a_gt1)
    have g123 : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := lt_trans g12 (lt_mul_of_one_lt_right (by omega) hp3a_gt1)
    have hgt : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := lt_trans g123 (lt_mul_of_one_lt_right (by omega) hp4a_gt1)
    dsimp only [n, M3, M2, M1]
    calc B = B * 1 := (mul_one B).symm
      _ < B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hgt hB_pos
      _ = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hM1_mem : M1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, M3, M2]; ring⟩, ?_⟩
    have hgt23 : 1 < p2 ^ a2 * p3 ^ a3 := lt_trans hp2a_gt1 (lt_mul_of_one_lt_right (by omega) hp3a_gt1)
    have hgt : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := lt_trans hgt23 (lt_mul_of_one_lt_right (by omega) hp4a_gt1)
    dsimp only [n, M3, M2]
    calc M1 = M1 * 1 := (mul_one M1).symm
      _ < M1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hgt hM1_pos
      _ = M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hM2_mem : M2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3 * p4 ^ a4, by dsimp only [n, M3]; ring⟩, ?_⟩
    have hgt : 1 < p3 ^ a3 * p4 ^ a4 := lt_trans hp3a_gt1 (lt_mul_of_one_lt_right (by omega) hp4a_gt1)
    dsimp only [n, M3]
    calc M2 = M2 * 1 := (mul_one M2).symm
      _ < M2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hgt hM2_pos
      _ = M2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hM3_mem : M3 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨p4 ^ a4, rfl⟩, lt_mul_of_one_lt_right hM3_pos hp4a_gt1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := def_to_lt B hB_pos (hPrim B hB_mem); rwa [hB_sum] at h
  · have h := def_to_lt M1 hM1_pos (hPrim M1 hM1_mem); rwa [hM1_sum] at h
  · have h := def_to_lt M2 hM2_pos (hPrim M2 hM2_mem); rwa [hM2_sum] at h
  · have h := def_to_lt M3 hM3_pos (hPrim M3 hM3_mem); rwa [hM3_sum] at h
  · intro ha4_ge2
    have hsplit_p4 : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by
      conv_lhs => rw [show a4 = (a4 - 1) + 1 by omega, pow_succ']
    have hgt1 : 1 < p4 ^ (a4 - 1) := one_lt_pow₀ (by omega) (by omega)
    have hM3p4_mem : M3 * p4 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p4 ^ (a4 - 1), by dsimp only [n]; rw [hsplit_p4]; ring⟩, ?_⟩
      dsimp only [n]; rw [hsplit_p4]
      calc M3 * p4 = (M3 * p4) * 1 := (mul_one _).symm
        _ < (M3 * p4) * p4 ^ (a4 - 1) := Nat.mul_lt_mul_of_pos_left hgt1 (Nat.mul_pos hM3_pos (by omega))
        _ = M3 * (p4 * p4 ^ (a4 - 1)) := by ring
    have hM3p4_sum : ∑ d ∈ (M3 * p4).divisors, d =
        320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) := by
      rw [sum_divisors_mul_coprime hcop_M3p4, hM3_sum]
      have hp4s : ∑ d ∈ p4.divisors, d = p4 + 1 := by
        have := sum_divisors_prime_pow_eq_sigmaPE hp4_p 1
        simp only [pow_one, sigmaPE_one] at this; omega
      rw [hp4s]
    have h := def_to_lt (M3 * p4) (Nat.mul_pos hM3_pos (by omega)) (hPrim (M3 * p4) hM3p4_mem)
    rwa [hM3p4_sum] at h

set_option maxHeartbeats 800000 in
private lemma h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', e7⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p19', e19⟩, xs3, h19, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p23', e23⟩, xs4, h23, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p31', e31⟩, xs5, h31, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p59', e59⟩, xs6, h59, hxs6, rfl⟩
  rw [List.forall₂_nil_left_iff] at hxs6; subst hxs6
  rcases h3 with ⟨_, rfl, _, he3_ex⟩
  rcases h7 with ⟨_, rfl, _, he7_ex⟩
  rcases h19 with ⟨_, rfl, he19, _⟩
  rcases h23 with ⟨_, rfl, he23, _⟩
  rcases h31 with ⟨_, rfl, he31, _⟩
  rcases h59 with ⟨_, rfl, he59, _⟩
  dsimp only at he19 he23 he31 he59
  have he3_eq : e3 = 3 := (he3_ex rfl).symm
  have he7_eq : e7 = 1 := (he7_ex rfl).symm
  subst he3_eq; subst he7_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [List.foldr] at hys
    obtain ⟨hp1_83, _, hp1_p, hp1_odd, ha1, hp12, _, hp2_p, hp2_odd, ha2,
            hp23, _, hp3_p, hp3_odd, ha3, hp34, _, hp4_p, hp4_odd, ha4, _⟩ := hys
    have hsum_all := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    have hn_eq : n = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, ← mul_assoc]
      have h189 : 3 ^ 3 * 7 ^ 1 = 189 := by norm_num
      rw [h189]
    have hsum_eq : ∑ d ∈ n.divisors, d =
        320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      have hs3 : sigmaPE 3 3 = 40 := by decide
      have hs7 : sigmaPE 7 1 = 8 := by decide
      have h320 : 40 * 8 = 320 := by norm_num
      dsimp only [n]
      rw [hsum_all]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        hs3, hs7, mul_one, ← mul_assoc, h320]
    clear hxs hxs1 hxs2 hxs3 hxs4 hxs5 hprimes hpw hsum_all hlen he3_ex he7_ex
    have hp2_89 : 89 ≤ p2 := prime_ge_89 hp2_p (by omega)
    have hp3_97 : 97 ≤ p3 := prime_ge_97 hp3_p (by omega)
    have hp4_101 : 101 ≤ p4 := prime_ge_101 hp4_p (by omega)
    have hn_lt' : 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT := by
      rw [← hn_eq]; exact hn_lt
    have hsum_eq' : ∑ d ∈ (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
        320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [← hn_eq]; exact hsum_eq
    have hPrim' : ∀ d ∈ (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient := by
      rw [← hn_eq]; exact hPrim
    obtain ⟨hB_def, hM1_def, hM2_def, hM3_def, hM3p4_def⟩ :=
      extract_defs hp1_83 hp1_p ha1 hp12 hp2_p ha2 hp23 hp3_p ha3 hp34 hp4_p ha4 hsum_eq' hPrim'
    have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
      have h1 : n.Abundant := hweird.1
      rw [Nat.Abundant] at h1
      have hn_pos : 0 < n := by rw [hn_eq]; positivity
      have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
        rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      omega
    have hB_lt := sigma_B_lt e19 e23 e31 e59
    have hBpos : 0 < 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 := by positivity
    have hAb' : 2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [← hn_eq, ← hsum_eq]; exact hAb
    have hp1_le217 : p1 ≤ 217 := p1_le_217_uncond hBpos hB_lt hp1_odd hp12 hp23 hp34 hAb'
    have h10_lt' : 10 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
        21 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
      sigma_mul_10_lt_21n hBpos hB_lt hp1_83 hp2_89 hp3_97 hp4_101
    set Δ := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases hge46 : 46 ≤ Δ
    · have hge46' : 46 ≤ 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
          2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
        rw [← hn_eq, ← hsum_eq]; exact hge46
      exact hweird.2 (by
        rw [hn_eq]
        exact close_ge46 he19 he23 he31 he59 hp1_83 hp1_le217 hp1_p ha1 hp12 hp2_89 hp2_p ha2
          hp23 hp3_97 hp3_p ha3 hp34 hp4_101 hp4_p ha4 hn_lt' hsum_eq' hAb' h10_lt' hge46')
    · -- 4 ∣ 320 ∣ σ(n) and Odd n give Δ % 4 = 2
      have h4_dvd_sigma : 4 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsum_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (by decide : 4 ∣ 320) _) _) _) _) _) _) _) _
      have hn_odd : Odd n := by
        rw [hn_eq]
        exact ((((((((by decide : Odd 189).mul ((by decide : Odd 19).pow)).mul
          ((by decide : Odd 23).pow)).mul ((by decide : Odd 31).pow)).mul
          ((by decide : Odd 59).pow)).mul (hp1_odd.pow)).mul (hp2_odd.pow)).mul
          (hp3_odd.pow)).mul (hp4_odd.pow)
      have hΔ_mod4 : Δ % 4 = 2 := by
        rcases h4_dvd_sigma with ⟨a, ha⟩
        rcases hn_odd with ⟨b, hb⟩
        dsimp only [Δ]; omega
      have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
      have hn_pos : 0 < n := by rw [hn_eq]; positivity
      have h82593_dvd : 82593 ∣ n := by
        rw [hn_eq]
        have h19d : 19 ∣ 19 ^ e19 := dvd_pow_self 19 (by omega)
        have h23d : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (by omega)
        have hbase : 82593 ∣ 189 * 19 ^ e19 * 23 ^ e23 :=
          show 189 * 19 * 23 ∣ 189 * 19 ^ e19 * 23 ^ e23 from
            Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 189 h19d) h23d
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbase _) _) _) _) _) _
      have h82593_le : 82593 ≤ n := Nat.le_of_dvd hn_pos h82593_dvd
      have close_pair : ∀ x y : ℕ, x < y → y < 82593 → x ∣ 82593 → y ∣ 82593 → x + y = Δ → False := by
        intro x y hxy hy hx_d hy_d hsum
        exact hweird.2 (pseudoperfect_of_complement hn_pos hAb (T := {x, y})
          (by intro d hd
              rw [Nat.mem_properDivisors]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl
              · exact ⟨dvd_trans hx_d h82593_dvd, by omega⟩
              · exact ⟨dvd_trans hy_d h82593_dvd, by omega⟩)
          (by rw [Finset.sum_pair (ne_of_lt hxy)]; exact hsum))
      have hΔ_split : Δ = 10 ∨ Δ = 22 ∨ Δ = 26 ∨ Δ = 30 ∨ Δ = 34 ∨ Δ = 38 ∨ Δ = 42 ∨
          (Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) := by omega
      rcases hΔ_split with h10 | h22 | h26 | h30 | h34 | h38 | h42 | hbad
      · exact close_pair 1 9 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 1 21 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 7 19 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 3 27 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 7 27 (by omega) (by omega) (by decide) (by decide) (by omega)
      · -- Δ = 38 = 1 + 3 + 7 + 27
        exact hweird.2 (pseudoperfect_of_complement hn_pos hAb (T := {1, 3, 7, 27})
          (by intro d hd
              rw [Nat.mem_properDivisors]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl
              · exact ⟨dvd_trans (by decide : 1 ∣ 82593) h82593_dvd, by omega⟩
              · exact ⟨dvd_trans (by decide : 3 ∣ 82593) h82593_dvd, by omega⟩
              · exact ⟨dvd_trans (by decide : 7 ∣ 82593) h82593_dvd, by omega⟩
              · exact ⟨dvd_trans (by decide : 27 ∣ 82593) h82593_dvd, by omega⟩)
          (by rw [show ∑ d ∈ ({1, 3, 7, 27} : Finset ℕ), d = 38 by decide]; exact h38.symm))
      · exact close_pair 19 23 (by omega) (by omega) (by decide) (by decide) (by omega)
      · have hDelta_eq : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
            2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ := by
          dsimp only [Δ]; rw [← hn_eq, ← hsum_eq]; omega
        exact close_bad_delta he19 he23 he31 he59 hp1_83 hp1_p hp1_odd ha1 hp12 hp2_89 hp2_p hp2_odd ha2
          hp23 hp3_97 hp3_p hp3_odd ha3 hp34 hp4_101 ha4 hn_lt' hB_def hM1_def hM2_def hM3_def hM3p4_def hDelta_eq hbad
  · simp at hlen

end Erdos470Cutoff83H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 :=
  Erdos470Cutoff83H2.h2_proof
