import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R17
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R17.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R17.H2

/-!
# Exponent-Parity Mod-3 Forcing and Squarefree `1 (mod 4)` Cofactor Sieve on `5^k · 11^h · 23^j`

Reduces `Erdos1052.erdos_1052.R2.H2.R17.H2` (fixed-core finiteness on `c = 5^k · 11^h · 23^j ≠ 5²·11²·23⁴`
with `2 ≤ k, h, j`) by proving unconditionally:

1. **Exact unitary sum formula**: for `a ≥ 5` and `2 ≤ k, h, j`, the unitary divisor sum of
   `b = 2^a · 5^k · 11^h · 23^j` is exactly
   `u = (1 + 2^a) * (1 + 5^k) * (1 + 11^h) * (1 + 23^j)`.
2. **Mod-3 forcing when any exponent is odd (`Odd k ∨ Odd h ∨ Odd j`)**:
   since `5 ≡ 11 ≡ 23 ≡ 2 (mod 3)`, any odd exponent forces `3 ∣ u` while `¬ 3 ∣ 2 * b`,
   forcing the simple prime `3 ∈ S` in the balance equation `u * ∏ (1 + p) = 2 * b * ∏ p`.
3. **Quadratic-reciprocity coprimality and squarefree cofactor elimination when `Even k, h, j`**:
   for even exponents, every odd prime factor `p` of `(1 + 5^k) / 2` or `(1 + 11^h) / 2`
   satisfies `p % 4 = 1` (ruling out `11` and `23`), while `(1 + 11^h) % 5 = 2` rules out `5`.
   Hence `M := ((1 + 5^k) / 2) * ((1 + 11^h) / 2)` is coprime to `2 * b`, forcing
   `M ∣ ∏ p ∈ S, p`. Since `∏ p ∈ S, p` is a product of distinct primes (squarefree), every
   triple `(k, h, j)` with `¬ Squarefree M` has an **empty** (unconditionally finite) set of
   solutions `a`, and for every squarefree triple all prime factors of `M` are forced into `S`.

This splits `Erdos1052.erdos_1052.R2.H2.R17.H2` into:
- `H1`: odd-exponent regime (`Odd k ∨ Odd h ∨ Odd j`) carrying forced `3 ∈ S`;
- `H2`: all-even squarefree-cofactor regime carrying `M.primeFactors ⊆ S` and `M ∣ ∏ p ∈ S, p`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R17_H2_R1

open Finset
open scoped BigOperators

/-- Odd-exponent regime (`Odd k ∨ Odd h ∨ Odd j`) on `c = 5^k · 11^h · 23^j`, carrying the
exact unitary sum factorization and the forced simple prime `3 ∈ S`. -/
def H1 : Prop :=
  ∀ k h j : ℕ, 2 ≤ k → 2 ≤ h → 2 ≤ j → (Odd k ∨ Odd h ∨ Odd j) →
    let c := 5^k * 11^h * 23^j
    {a : ℕ | let b := 2^a*c
             let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ 3 ∈ S ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u = (1 + 2^a) * (1 + 5^k) * (1 + 11^h) * (1 + 23^j) ∧
                 u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p}.Finite

/-- All-even squarefree-cofactor regime (`Even k ∧ Even h ∧ Even j`, `c ≠ 5²·11²·23⁴`,
`Squarefree (((1 + 5^k) / 2) * ((1 + 11^h) / 2))`), carrying forced cofactor divisibility
`((1 + 5^k) / 2) * ((1 + 11^h) / 2) ∣ ∏ p ∈ S, p` and forced prime inclusion into `S`. -/
def H2 : Prop :=
  ∀ k h j : ℕ, 2 ≤ k → 2 ≤ h → 2 ≤ j → Even k → Even h → Even j →
    5^k * 11^h * 23^j ≠ 846519025 →
    Squarefree (((1 + 5^k) / 2) * ((1 + 11^h) / 2)) →
    let c := 5^k * 11^h * 23^j
    {a : ℕ | let b := 2^a*c
             let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u = (1 + 2^a) * (1 + 5^k) * (1 + 11^h) * (1 + 23^j) ∧
                 (((1 + 5^k) / 2) * ((1 + 11^h) / 2)).primeFactors ⊆ S ∧
                 ((1 + 5^k) / 2) * ((1 + 11^h) / 2) ∣ ∏ p ∈ S, p ∧
                 u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p}.Finite

lemma u_eq_prod_core {a k h j : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hh : 1 ≤ h) (hj : 1 ≤ j) :
    let b := 2^a * (5^k * 11^h * 23^j)
    ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) =
      (1 + 2^a) * (1 + 5^k) * (1 + 11^h) * (1 + 23^j) := by
  intro b
  have h2 : Nat.Prime 2 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  have hb_pf : b.primeFactors = {2, 5, 11, 23} := by
    simp only [b]
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_prime_pow (by omega) h2,
      Nat.primeFactors_prime_pow (by omega) h5,
      Nat.primeFactors_prime_pow (by omega) h11,
      Nat.primeFactors_prime_pow (by omega) h23]
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hb_fac : ∀ q : ℕ, b.factorization q =
      (if 2 = q then a else 0) + ((if 5 = q then k else 0) +
        (if 11 = q then h else 0) + (if 23 = q then j else 0)) := by
    intro q
    simp only [b]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      h2.factorization_pow, h5.factorization_pow, h11.factorization_pow, h23.factorization_pow]
    simp [Finsupp.single_apply]
  rw [hb_pf]
  have h2n : (2 : ℕ) ∉ ({5, 11, 23} : Finset ℕ) := by decide
  have h5n : (5 : ℕ) ∉ ({11, 23} : Finset ℕ) := by decide
  have h11n : (11 : ℕ) ∉ ({23} : Finset ℕ) := by decide
  rw [Finset.prod_insert h2n, Finset.prod_insert h5n, Finset.prod_insert h11n,
    Finset.prod_singleton]
  simp only [hb_fac]
  norm_num
  ring

lemma prime_dvd_two_mul_core {a k h j p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ 2 * (2^a * (5^k * 11^h * 23^j))) :
    p = 2 ∨ p = 5 ∨ p = 11 ∨ p = 23 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp h2).mp h)
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp h2).mp (hp.dvd_of_dvd_pow h))
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp h5).mp (hp.dvd_of_dvd_pow h)))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp h11).mp
            (hp.dvd_of_dvd_pow h))))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp h23).mp
          (hp.dvd_of_dvd_pow h))))

lemma three_dvd_one_add_odd_pow {x e : ℕ} (hx : x % 3 = 2) (he : Odd e) :
    3 ∣ 1 + x ^ e := by
  obtain ⟨m, rfl⟩ := he
  have hpow : ∀ t : ℕ, x ^ (2 * t + 1) % 3 = 2 := by
    intro t
    induction t with
    | zero => simpa using hx
    | succ r ih =>
      have hxx : (x * x) % 3 = 1 := by rw [Nat.mul_mod, hx]
      have hstep : x ^ (2 * (r + 1) + 1) = x ^ (2 * r + 1) * (x * x) := by ring
      rw [hstep, Nat.mul_mod, ih, hxx]
  have hm := hpow m
  omega

lemma three_mem_of_odd_exp {a k h j : ℕ} {S : Finset ℕ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hh : 1 ≤ h) (hj : 1 ≤ j)
    (hodd : Odd k ∨ Odd h ∨ Odd j)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * (5^k * 11^h * 23^j))
    (hbal : (∏ q ∈ (2^a * (5^k * 11^h * 23^j)).primeFactors,
        (1 + q ^ (2^a * (5^k * 11^h * 23^j)).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2^a * (5^k * 11^h * 23^j))) * ∏ p ∈ S, p) :
    3 ∈ S := by
  have hu := u_eq_prod_core ha hk hh hj
  dsimp only at hu
  have h3u : 3 ∣ (1 + 2^a) * (1 + 5^k) * (1 + 11^h) * (1 + 23^j) := by
    rcases hodd with hko | hho | hjo
    · have h3 : 3 ∣ 1 + 5^k := three_dvd_one_add_odd_pow (by norm_num) hko
      exact (((h3.mul_left _).mul_right _).mul_right _)
    · have h3 : 3 ∣ 1 + 11^h := three_dvd_one_add_odd_pow (by norm_num) hho
      exact ((h3.mul_left _).mul_right _)
    · have h3 : 3 ∣ 1 + 23^j := three_dvd_one_add_odd_pow (by norm_num) hjo
      exact h3.mul_left _
  have h3rhs : 3 ∣ (2 * (2^a * (5^k * 11^h * 23^j))) * ∏ p ∈ S, p := by
    rw [← hbal, hu]
    exact h3u.mul_right _
  have h3not : ¬ 3 ∣ 2 * (2^a * (5^k * 11^h * 23^j)) := by
    intro hd
    rcases prime_dvd_two_mul_core Nat.prime_three hd with h | h | h | h <;> norm_num at h
  have h3prod : 3 ∣ ∏ p ∈ S, p := (Nat.prime_three.dvd_mul.mp h3rhs).resolve_left h3not
  obtain ⟨p, hpS, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3prod
  have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hpS).1).mp h3p
  exact hp3 ▸ hpS

lemma one_add_even_pow_mod_eight {x e : ℕ} (hx : Odd x) (he : Even e) :
    (1 + x ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hx
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ r : ℕ, (2 * t + 1) ^ (2 * r) % 8 = 1 := by
    intro r
    rw [pow_mul]
    induction r with
    | zero => simp
    | succ s ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma prime_dvd_one_add_even_pow_mod_four {x e p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : Even e) (hdvd : p ∣ 1 + x ^ e) :
    p % 4 = 1 := by
  obtain ⟨m, rfl⟩ := he
  have : Fact p.Prime := ⟨hp⟩
  have hpow : x ^ (m + m) = (x ^ m) ^ 2 := by rw [← pow_mul, mul_two]
  rw [hpow] at hdvd
  have hz : ((1 + (x ^ m) ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  have hsq : ((x : ZMod p) ^ m) ^ 2 = -1 := by
    calc ((x : ZMod p) ^ m) ^ 2 = (1 + ((x : ZMod p) ^ m) ^ 2) - 1 := by ring
      _ = 0 - 1 := by rw [hz]
      _ = -1 := by ring
  have hne3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hodd
  omega

lemma eleven_even_pow_mod_five {h : ℕ} (hh : Even h) :
    (1 + 11 ^ h) % 5 = 2 := by
  obtain ⟨m, rfl⟩ := hh
  have hpow : ∀ t : ℕ, 11 ^ (2 * t) % 5 = 1 := by
    intro t
    rw [pow_mul]
    induction t with
    | zero => simp
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma coprime_half_five_two_mul_core {a k h j : ℕ} (hk : 1 ≤ k) (hke : Even k) :
    Nat.Coprime ((1 + 5 ^ k) / 2) (2 * (2^a * (5^k * 11^h * 23^j))) := by
  have hmod8 : (1 + 5 ^ k) % 8 = 2 := one_add_even_pow_mod_eight ⟨2, by norm_num⟩ hke
  have h2mul : 2 * ((1 + 5 ^ k) / 2) = 1 + 5 ^ k := by omega
  refine Nat.coprime_of_dvd fun p hp hpM hpb => ?_
  have hp_sum : p ∣ 1 + 5 ^ k := hpM.trans ⟨2, by rw [mul_comm, h2mul]⟩
  rcases prime_dvd_two_mul_core hp hpb with rfl | rfl | rfl | rfl
  · obtain ⟨t, ht⟩ := hpM; omega
  · have h5pow : 5 ∣ 5 ^ k := dvd_pow_self 5 (by omega)
    have h1 : 5 ∣ 1 := by
      have hsub := Nat.dvd_sub hp_sum h5pow
      simp only [Nat.add_sub_cancel] at hsub
      exact hsub
    exact (by norm_num : Nat.Prime 5).not_dvd_one h1
  · have hm4 := prime_dvd_one_add_even_pow_mod_four (by norm_num) (by norm_num) hke hp_sum
    norm_num at hm4
  · have hm4 := prime_dvd_one_add_even_pow_mod_four (by norm_num) (by norm_num) hke hp_sum
    norm_num at hm4

lemma coprime_half_eleven_two_mul_core {a k h j : ℕ} (hhe : Even h) :
    Nat.Coprime ((1 + 11 ^ h) / 2) (2 * (2^a * (5^k * 11^h * 23^j))) := by
  have hmod8 : (1 + 11 ^ h) % 8 = 2 := one_add_even_pow_mod_eight ⟨5, by norm_num⟩ hhe
  have h2mul : 2 * ((1 + 11 ^ h) / 2) = 1 + 11 ^ h := by omega
  refine Nat.coprime_of_dvd fun p hp hpM hpb => ?_
  have hp_sum : p ∣ 1 + 11 ^ h := hpM.trans ⟨2, by rw [mul_comm, h2mul]⟩
  rcases prime_dvd_two_mul_core hp hpb with rfl | rfl | rfl | rfl
  · obtain ⟨t, ht⟩ := hpM; omega
  · have hm5 := eleven_even_pow_mod_five hhe
    obtain ⟨t, ht⟩ := hp_sum
    omega
  · have hm4 := prime_dvd_one_add_even_pow_mod_four (by norm_num) (by norm_num) hhe hp_sum
    norm_num at hm4
  · have hm4 := prime_dvd_one_add_even_pow_mod_four (by norm_num) (by norm_num) hhe hp_sum
    norm_num at hm4

lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT, Nat.squarefree_mul_iff]
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    refine ⟨?_, hp.squarefree, ih hT⟩
    exact Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))

lemma primeFactors_subset_of_dvd_prod_primes {S : Finset ℕ} {M : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hdvd : M ∣ ∏ p ∈ S, p) :
    M.primeFactors ⊆ S := by
  intro r hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  obtain ⟨p, hpS, hrp_dvd⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp (hrM.trans hdvd)
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hrp (hS p hpS)).mp hrp_dvd
  exact heq ▸ hpS

lemma cofactor_prod_dvd_of_even_exp {a k h j : ℕ} {S : Finset ℕ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hh : 1 ≤ h) (hj : 1 ≤ j)
    (hke : Even k) (hhe : Even h)
    (hbal : (∏ q ∈ (2^a * (5^k * 11^h * 23^j)).primeFactors,
        (1 + q ^ (2^a * (5^k * 11^h * 23^j)).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2^a * (5^k * 11^h * 23^j))) * ∏ p ∈ S, p) :
    ((1 + 5 ^ k) / 2) * ((1 + 11 ^ h) / 2) ∣ ∏ p ∈ S, p := by
  have hu := u_eq_prod_core ha hk hh hj
  dsimp only at hu
  have hmod5 : (1 + 5 ^ k) % 8 = 2 := one_add_even_pow_mod_eight ⟨2, by norm_num⟩ hke
  have hmod11 : (1 + 11 ^ h) % 8 = 2 := one_add_even_pow_mod_eight ⟨5, by norm_num⟩ hhe
  have h25 : 2 * ((1 + 5 ^ k) / 2) = 1 + 5 ^ k := by omega
  have h211 : 2 * ((1 + 11 ^ h) / 2) = 1 + 11 ^ h := by omega
  have hdvd_u : ((1 + 5 ^ k) / 2) * ((1 + 11 ^ h) / 2) ∣
      (1 + 2^a) * (1 + 5^k) * (1 + 11^h) * (1 + 23^j) := by
    refine ⟨4 * (1 + 2^a) * (1 + 23^j), ?_⟩
    calc (1 + 2^a) * (1 + 5^k) * (1 + 11^h) * (1 + 23^j)
        = (1 + 2^a) * (2 * ((1 + 5 ^ k) / 2)) * (2 * ((1 + 11 ^ h) / 2)) * (1 + 23^j) := by
          rw [h25, h211]
      _ = ((1 + 5 ^ k) / 2) * ((1 + 11 ^ h) / 2) * (4 * (1 + 2^a) * (1 + 23^j)) := by ring
  have hdvd_rhs : ((1 + 5 ^ k) / 2) * ((1 + 11 ^ h) / 2) ∣
      (2 * (2^a * (5^k * 11^h * 23^j))) * ∏ p ∈ S, p := by
    rw [← hbal, hu]
    exact hdvd_u.mul_right _
  have hcop : Nat.Coprime (((1 + 5 ^ k) / 2) * ((1 + 11 ^ h) / 2))
      (2 * (2^a * (5^k * 11^h * 23^j))) :=
    (coprime_half_five_two_mul_core hk hke).mul_left (coprime_half_eleven_two_mul_core hhe)
  exact hcop.dvd_of_dvd_mul_left hdvd_rhs

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R17.H2 := by
  intro h1 h2 k h j hk hh hj hne
  by_cases hodd : Odd k ∨ Odd h ∨ Odd j
  · refine (h1 k h j hk hh hj hodd).subset ?_
    rintro a ⟨ha5, S, hcard, hsub, hSp, hbal⟩
    refine ⟨ha5, S, hcard, ?_, hsub, hSp, ?_, hbal⟩
    · exact three_mem_of_odd_exp (by omega) (by omega) (by omega) (by omega) hodd hSp hbal
    · exact u_eq_prod_core (by omega) (by omega) (by omega) (by omega)
  · have hke : Even k := Nat.not_odd_iff_even.mp (fun h' => hodd (Or.inl h'))
    have hhe : Even h := Nat.not_odd_iff_even.mp (fun h' => hodd (Or.inr (Or.inl h')))
    have hje : Even j := Nat.not_odd_iff_even.mp (fun h' => hodd (Or.inr (Or.inr h')))
    by_cases hsq : Squarefree (((1 + 5 ^ k) / 2) * ((1 + 11 ^ h) / 2))
    · refine (h2 k h j hk hh hj hke hhe hje hne hsq).subset ?_
      rintro a ⟨ha5, S, hcard, hsub, hSp, hbal⟩
      have hdvd := cofactor_prod_dvd_of_even_exp (by omega) (by omega) (by omega) (by omega)
        hke hhe hbal
      have hpf := primeFactors_subset_of_dvd_prod_primes (fun p hp => (hSp p hp).1) hdvd
      refine ⟨ha5, S, hcard, hsub, hSp, ?_, hpf, hdvd, hbal⟩
      exact u_eq_prod_core (by omega) (by omega) (by omega) (by omega)
    · refine (Set.finite_empty : (∅ : Set ℕ).Finite).subset ?_
      rintro a ⟨ha5, S, _, _, hSp, hbal⟩
      exfalso
      have hdvd := cofactor_prod_dvd_of_even_exp (by omega) (by omega) (by omega) (by omega)
        hke hhe hbal
      have hsq_prod := squarefree_prod_primes (fun p hp => (hSp p hp).1)
      exact hsq (hsq_prod.squarefree_of_dvd hdvd)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R17_H2_R1
