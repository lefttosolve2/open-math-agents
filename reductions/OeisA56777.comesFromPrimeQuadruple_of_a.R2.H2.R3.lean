import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R3
-- Credit: @flash631

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R3

namespace EvenCase

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem sigma_two_pow_mul_prime {p : ℕ} (k : ℕ) (hp : p.Prime) (ho : Odd p) :
    σ 1 (2 ^ k * p) = σ 1 ((2 : ℕ) ^ k) * (p + 1) := by
  have hs : σ 1 p = p + 1 := by simpa using sigma_one_apply_prime_pow (i := 1) hp
  rw [isMultiplicative_sigma.map_mul_of_coprime (ho.coprime_two_left.pow_left k), hs]

/-- If the totient jump matches the distance from `4 * p`, the positive partner must be
`16 * u` for an odd prime `u`, with `p = 4 * u + 3`. -/
theorem four_times_prime_partner_of_totient {p m : ℕ} (hp : p.Prime) (hop : Odd p)
    (hm : m ≠ 0) (hg : 4 * p + 12 = m ∨ m + 12 = 4 * p)
    (hphi : (4 * p).totient + m = m.totient + 4 * p) :
    ∃ u : ℕ, u.Prime ∧ Odd u ∧ m = 16 * u ∧ p = 4 * u + 3 := by
  obtain ⟨k, u, huo, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hpodd := Nat.odd_iff.mp hop
  have huodd := Nat.odd_iff.mp huo
  have hk : 3 ≤ k := by
    by_contra h
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      norm_num at hmu <;> omega
  obtain ⟨v, rfl⟩ : ∃ v, k = v + 1 := ⟨k - 1, by omega⟩
  have hfp : (4 * p).totient = 2 * (p - 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.totient_mul (hop.coprime_two_left.pow_left 2),
      Nat.totient_prime hp, show ((2 : ℕ) ^ 2).totient = 2 by decide]
  have hfm : m.totient = 2 ^ v * u.totient := by
    rw [hmu, Nat.totient_mul (huo.coprime_two_left.pow_left (v + 1)),
      Nat.totient_prime_pow_succ Nat.prime_two v]
    simp
  have hm2 : m = 2 * (2 ^ v * u) := by rw [hmu, pow_succ', mul_assoc]
  have hbound := Nat.mul_le_mul_left (2 ^ v) (Nat.totient_le u)
  have hp2 := hp.two_le
  rw [hfp, hfm] at hphi
  have hlow : m + 12 = 4 * p := by omega
  have hdef : 2 ^ v * (u - u.totient) = 8 := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hu1 : 1 < u := by
    by_contra h
    have hunit : u = 1 := by omega
    simp [hunit] at hdef
  have hphieven := Nat.even_iff.mp (Nat.totient_even (show 2 < u by omega))
  have hv2 : 4 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ v by omega)
  have hdefle : u - u.totient ≤ 2 := by
    by_contra h
    have hbig := Nat.mul_le_mul hv2 (show 3 ≤ u - u.totient by omega)
    omega
  have hdefpos : u - u.totient ≠ 0 := by
    intro h
    simp [h] at hdef
  have hphi_le := Nat.totient_le u
  have hdef1 : u - u.totient = 1 := by omega
  have hpow : 2 ^ v = 8 := by simpa [hdef1] using hdef
  have hv : v = 3 := Nat.pow_right_injective (by decide) (show (2 : ℕ) ^ v = 2 ^ 3 from hpow)
  have hup : u.Prime := (Nat.totient_eq_iff_prime (show 0 < u by omega)).mp (by omega)
  have hm16 : m = 16 * u := by norm_num [hmu, hv]
  exact ⟨u, hup, huo, hm16, by omega⟩

/-- No positive integer at distance twelve from four times an odd prime has both required jumps
in totient and sum of divisors. -/
theorem no_four_times_prime_pair {p m : ℕ} (hp : p.Prime) (hop : Odd p)
    (hm : m ≠ 0) (hg : 4 * p + 12 = m ∨ m + 12 = 4 * p)
    (hphi : (4 * p).totient + m = m.totient + 4 * p)
    (hsigma : σ 1 (4 * p) + m = σ 1 m + 4 * p) : False := by
  have hsigp : σ 1 (4 * p) = 7 * (p + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, sigma_two_pow_mul_prime 2 hp hop,
      show σ 1 ((2 : ℕ) ^ 2) = 7 by decide]
  obtain ⟨u, hup, huo, rfl, rfl⟩ := four_times_prime_partner_of_totient hp hop hm hg hphi
  have hsigm : σ 1 (16 * u) = 31 * (u + 1) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, sigma_two_pow_mul_prime 4 hup huo,
      show σ 1 ((2 : ℕ) ^ 4) = 31 by decide]
  rw [hsigp, hsigm] at hsigma
  omega

end EvenCase

namespace DivisorExcessCase

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

private theorem totient_eq_sum_moebius {n : ℕ} (hn : 0 < n) :
    (n.totient : ℤ) = ∑ d ∈ n.divisors, μ d * (n / d : ℕ) := by
  have hsum : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, (d.totient : ℤ) = (m : ℤ) := by
    intro m _
    exact_mod_cast Nat.sum_totient m
  have h := (sum_eq_iff_sum_mul_moebius_eq.mp hsum) n hn
  rw [← Nat.map_div_right_divisors, Finset.sum_map] at h
  exact h.symm

/-- Removing the divisor (1) leaves a sum of nonnegative contributions. -/
theorem divisorExcess_eq_sum {n : ℕ} (hn : 0 < n) :
    ((σ 1 n : ℤ) + n.totient - 2 * n) = ∑ d ∈ n.divisors.erase 1, (1 + μ d) * (n / d : ℕ) := by
  have hσ : (σ 1 n : ℤ) = ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) := by
    rw [sigma_one_apply, Nat.cast_sum, Nat.sum_div_divisors]
  have hfull : (∑ d ∈ n.divisors, (1 + μ d) * (n / d : ℕ)) =
      (σ 1 n : ℤ) + n.totient := by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib, ← hσ, ← totient_eq_sum_moebius hn]
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
  have h := Finset.sum_erase_add n.divisors (fun d : ℕ => (1 + μ d) * (n / d : ℕ)) h1
  rw [hfull, moebius_apply_one, Nat.div_one] at h
  omega

private theorem divisor_term_nonneg (n d : ℕ) : 0 ≤ (1 + μ d) * (n / d : ℕ) := by
  apply mul_nonneg _ (Int.natCast_nonneg _)
  have h := (abs_le.mp (abs_moebius_le_one (n := d))).1
  omega

private theorem moebius_mul_primes_nonneg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    0 ≤ μ (p * q) := by
  by_cases heq : p = q
  · subst q
    rw [← pow_two, moebius_apply_prime_pow hp (by decide : (2 : ℕ) ≠ 0)]
    norm_num
  · rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr heq),
      moebius_apply_prime hp, moebius_apply_prime hq]
    norm_num

/-- A divisor that is the product of two primes contributes at least its complementary divisor
to the excess. The two primes may coincide. -/
theorem quotient_le_divisorExcess_of_mul_primes {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (hd : p * q ∣ n) :
    ((n / (p * q) : ℕ) : ℤ) ≤ ((σ 1 n : ℤ) + n.totient - 2 * n) := by
  rw [divisorExcess_eq_sum hn]
  have hm : p * q ∈ n.divisors.erase 1 := by
    apply Finset.mem_erase.mpr
    have hprod : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    exact ⟨by omega, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩
  apply le_trans _ (Finset.single_le_sum (f := fun d => (1 + μ d) * (n / d : ℕ))
    (fun d _ => divisor_term_nonneg n d) hm)
  have hcoeff : (1 : ℤ) ≤ 1 + μ (p * q) := by have := moebius_mul_primes_nonneg hp hq; omega
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff (Int.natCast_nonneg (n / (p * q)))

/-- Four or more prime factors, counted with multiplicity, give excess at least nine on odd
integers. -/
theorem nine_le_divisorExcess_of_odd_of_omega_ge_four {n : ℕ} (ho : Odd n)
    (hΩ : 4 ≤ n.primeFactorsList.length) : 9 ≤ ((σ 1 n : ℤ) + n.totient - 2 * n) := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  match h : n.primeFactorsList with
  | p :: q :: r :: s :: rest =>
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])
      have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])
      have hs : s.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])
      have hprod : n = (p * q) * ((r * s) * rest.prod) := by
        simpa only [h, List.prod_cons, mul_assoc] using (Nat.prod_primeFactorsList hn).symm
      rw [hprod] at ho
      obtain ⟨hrs, hrest⟩ := Nat.odd_mul.mp (Nat.odd_mul.mp ho).2
      obtain ⟨hro, hso⟩ := Nat.odd_mul.mp hrs
      have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hro; omega
      have hs3 : 3 ≤ s := by have := hs.two_le; have := Nat.odd_iff.mp hso; omega
      have ht1 : 1 ≤ rest.prod := by have := Nat.odd_iff.mp hrest; omega
      have hlarge : 9 ≤ (r * s) * rest.prod := Nat.mul_le_mul (Nat.mul_le_mul hr3 hs3) ht1
      have hquot : n / (p * q) = (r * s) * rest.prod := by
        rw [hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
      exact le_trans (by rw [hquot]; exact_mod_cast hlarge)
        (quotient_le_divisorExcess_of_mul_primes (Nat.pos_of_ne_zero hn) hp hq
          ⟨_, hprod⟩)
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [h] at hΩ

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

/-- The excess is one for prime squares and two for products of distinct primes. -/
theorem divisorExcess_one_or_two_of_omega_two {n : ℕ}
    (hΩ : n.primeFactorsList.length = 2) :
    ((σ 1 n : ℤ) + n.totient - 2 * n) = 1 ∨ ((σ 1 n : ℤ) + n.totient - 2 * n) = 2 := by
  have hn : n ≠ 0 := by rintro rfl; simp [Nat.primeFactorsList_zero] at hΩ
  match h : n.primeFactorsList with
  | [p, q] =>
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])
      have hprod : n = p * q := by
        simpa only [h, List.prod_cons, List.prod_nil, mul_one] using
          (Nat.prod_primeFactorsList hn).symm
      rw [hprod]
      rcases eq_or_ne p q with rfl | hpq
      · left
        have hσ : σ 1 (p ^ 2) = 1 + p + p ^ 2 := by
          simp [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
        rw [← pow_two]
        simp only [hσ, Nat.totient_prime_pow_succ hp 1, pow_one,
          Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_sub hp.one_lt.le]
        ring
      · right
        have hc := (Nat.coprime_primes hp hq).mpr hpq
        simp only [isMultiplicative_sigma.map_mul_of_coprime hc,
          Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq, sigma_prime hp,
          sigma_prime hq, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
          Nat.cast_sub hp.one_lt.le, Nat.cast_sub hq.one_lt.le]
        ring
  | [] | [_] | _ :: _ :: _ :: _ =>
      simp [h] at hΩ

/-- A pair of endpoints congruent to two modulo four cannot have three versus at least five prime
factors and equal totient and divisor-sum jumps across a gap of twelve. -/
theorem no_two_mod_four_three_ge_five_pair {a b : ℕ}
    (hoa : Odd a) (hob : Odd b) (ha : (2 * a).primeFactorsList.length = 3)
    (hb : 5 ≤ (2 * b).primeFactorsList.length)
    (hgap : 2 * a + 12 = 2 * b ∨ 2 * b + 12 = 2 * a)
    (hφ : (2 * a).totient + 2 * b = (2 * b).totient + 2 * a)
    (hσ : σ 1 (2 * a) + 2 * b = σ 1 (2 * b) + 2 * a) : False := by
  have length_mul_two (k : ℕ) (hk : Odd k) :
      (2 * k).primeFactorsList.length = k.primeFactorsList.length + 1 := by
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    simpa [Nat.primeFactorsList_prime Nat.prime_two] using
      (Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ≠ 0) hk0).length_eq
  rw [length_mul_two a hoa] at ha
  rw [length_mul_two b hob] at hb
  have hsmall := divisorExcess_one_or_two_of_omega_two (n := a) (by omega)
  have hlarge := nine_le_divisorExcess_of_odd_of_omega_ge_four hob (by omega)
  rw [Nat.totient_mul hoa.coprime_two_left, Nat.totient_mul hob.coprime_two_left,
    show Nat.totient 2 = 1 by decide, one_mul, one_mul] at hφ
  rw [isMultiplicative_sigma.map_mul_of_coprime hoa.coprime_two_left,
    isMultiplicative_sigma.map_mul_of_coprime hob.coprime_two_left,
    show σ 1 2 = 3 by decide] at hσ
  omega

private theorem length_prime_pow_mul {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (p ^ k * n).primeFactorsList.length = k + n.primeFactorsList.length := by
  simpa [hp.primeFactorsList_pow] using
    (Nat.perm_primeFactorsList_mul (pow_ne_zero k hp.ne_zero) hn).length_eq

private theorem odd_prod_ge_pow_three (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p)
    (ho : Odd l.prod) : 3 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
      obtain ⟨hpo, hlo⟩ := Nat.odd_mul.mp ho
      have hp2 := (hp p (by simp)).two_le
      have hp3 : 3 ≤ p := by have := Nat.odd_iff.mp hpo; omega
      have hl : ∀ q ∈ l, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem p hq)
      simpa only [List.length_cons, pow_succ', List.prod_cons] using
        Nat.mul_le_mul hp3 (ih hl hlo)

private theorem odd_ge_pow_three {n : ℕ} (ho : Odd n) :
    3 ^ n.primeFactorsList.length ≤ n := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  have hprod := Nat.prod_primeFactorsList hn
  have hp : ∀ p ∈ n.primeFactorsList, p.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  have hodd : Odd n.primeFactorsList.prod := by rwa [hprod]
  simpa only [hprod] using odd_prod_ge_pow_three n.primeFactorsList hp hodd

private theorem totient_add_le_mul {r s : ℕ} (hr : 2 ≤ r) (hs : s ≠ 0) :
    (r * s).totient + s ≤ r * s := by
  have hspos := Nat.pos_of_ne_zero hs
  have hrs : s < r * s := by
    have := Nat.mul_le_mul_right s hr
    omega
  have hzero : r * s ≠ 0 := by omega
  have hsubset : s.divisors ⊆ (r * s).divisors.erase (r * s) := by
    intro d hd
    obtain ⟨hds, _⟩ := Nat.mem_divisors.mp hd
    refine Finset.mem_erase.mpr ⟨(lt_of_le_of_lt (Nat.le_of_dvd hspos hds) hrs).ne, ?_⟩
    exact Nat.mem_divisors.mpr ⟨hds.trans (dvd_mul_left s r), hzero⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (f := Nat.totient) (fun _ _ _ => Nat.zero_le _)
  rw [Nat.sum_totient] at h
  have hsum := Finset.sum_erase_add (r * s).divisors Nat.totient
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hzero⟩)
  rw [Nat.sum_totient] at hsum
  omega

private theorem totient_add_twentyseven_le {n : ℕ} (ho : Odd n)
    (hlen : 4 ≤ n.primeFactorsList.length) : n.totient + 27 ≤ n := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  match h : n.primeFactorsList with
  | [] => simp [h] at hlen
  | r :: l =>
      have hp : r.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])
      have hprod : n = r * l.prod := by
        simpa only [h, List.prod_cons] using (Nat.prod_primeFactorsList hn).symm
      have hlo := (Nat.odd_mul.mp (hprod ▸ ho)).2
      have hl0 : l.prod ≠ 0 := by
        intro hzero
        simp [hzero] at hlo
      have hpr : ∀ p ∈ l, p.Prime := by
        intro p hp
        exact Nat.prime_of_mem_primeFactorsList (n := n) (by rw [h]; exact List.mem_cons_of_mem r hp)
      have hl3 : 3 ≤ l.length := by simp only [h, List.length_cons] at hlen; omega
      have hl27 : 27 ≤ l.prod :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hl3)
          (odd_prod_ge_pow_three l hpr hlo)
      rw [hprod]
      have h := totient_add_le_mul hp.two_le hl0
      omega

/-- An odd three-versus-at-least-five pair over a gap of twelve cannot have endpoints
`9 * p` and `3 * y` with `p ≠ 3` prime. -/
theorem no_nine_mul_prime_vs_ge_five {p y : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hoy : Odd y) (hm : 5 ≤ (3 * y).primeFactorsList.length)
    (hg : 9 * p + 12 = 3 * y ∨ 3 * y + 12 = 9 * p)
    (hφ : (9 * p).totient + 3 * y = (3 * y).totient + 9 * p) : False := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hoy
  have hpy : ¬ 3 ∣ y := by rintro ⟨s, hs⟩; omega
  have hpp : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hcp : (9 : ℕ).Coprime p := (Nat.prime_three.coprime_iff_not_dvd.mpr hpp).pow_left 2
  have hcy := Nat.prime_three.coprime_iff_not_dvd.mpr hpy
  have hylen : (3 * y).primeFactorsList.length = 1 + y.primeFactorsList.length := by
    simpa only [pow_one] using length_prime_pow_mul (k := 1) Nat.prime_three hy0
  have hbound := totient_add_twentyseven_le hoy (show 4 ≤ y.primeFactorsList.length by omega)
  rw [Nat.totient_mul hcp, Nat.totient_mul hcy, show Nat.totient 9 = 6 by decide,
    show Nat.totient 3 = 2 by decide, Nat.totient_prime hp] at hφ
  have := hp.one_lt
  omega

private theorem twice_sigma_three_pow_succ (k : ℕ) :
    2 * (σ 1 (3 ^ (k + 1)) : ℤ) = 9 * (3 : ℤ) ^ k - 1 := by
  have hsum (n : ℕ) : 2 * (∑ i ∈ Finset.range n, (3 : ℤ) ^ i) = (3 : ℤ) ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  push_cast
  rw [hsum, pow_succ, pow_succ]
  ring

private theorem excess_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ ((σ 1 n : ℤ) + n.totient - 2 * n) := by
  rw [divisorExcess_eq_sum hn]
  exact Finset.sum_nonneg (fun d _ => divisor_term_nonneg n d)

private theorem self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

/-- An odd three-factor endpoint with exactly one factor of three cannot have an at-least-five
factor partner across a gap of twelve. -/
theorem no_three_mul_coprime_vs_ge_five {x m : ℕ} (hx3 : ¬ 3 ∣ x)
    (hx : x.primeFactorsList.length = 2) (hmo : Odd m) (hm : 5 ≤ m.primeFactorsList.length)
    (hg : 3 * x + 12 = m ∨ m + 12 = 3 * x)
    (hφ : (3 * x).totient + m = m.totient + 3 * x)
    (hσ : σ 1 (3 * x) + m = σ 1 m + 3 * x) : False := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmo
  have hm3 : 3 ∣ m := ⟨m / 3, by omega⟩
  obtain ⟨k, b, hb3, hmb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by decide)
  cases k with
  | zero =>
      rw [hmb] at hm3
      exact hb3 (by simpa using hm3)
  | succ k =>
      have hbc := (Nat.prime_three.coprime_iff_not_dvd.mpr hb3).pow_left (k + 1)
      have hxc := Nat.prime_three.coprime_iff_not_dvd.mpr hx3
      have hbo := (Nat.odd_mul.mp (hmb ▸ hmo)).2
      have hb0 : b ≠ 0 := by rintro rfl; simp at hbo
      let T : ℤ := (3 : ℤ) ^ k
      have hmZ : (m : ℤ) = 3 * (T * (b : ℤ)) := by
        rw [hmb, pow_succ']
        push_cast
        simp only [T, mul_assoc]
      have hgap : T * (b : ℤ) - x = 4 ∨ T * (b : ℤ) - x = -4 := by
        have hgZ : 3 * (x : ℤ) + 12 = m ∨ (m : ℤ) + 12 = 3 * (x : ℤ) := by
          exact_mod_cast hg
        rw [hmZ] at hgZ
        omega
      have hφZ' : ((3 * x).totient : ℤ) + (m : ℤ) = (m.totient : ℤ) + 3 * (x : ℤ) := by
        exact_mod_cast hφ
      rw [hmZ, hmb, Nat.totient_mul hxc, Nat.totient_mul hbc,
        show Nat.totient 3 = 2 by decide, Nat.totient_prime_pow_succ Nat.prime_three k] at hφZ'
      have hφZ : 2 * (x.totient : ℤ) + 3 * (T * (b : ℤ)) =
          2 * (T * (b.totient : ℤ)) + 3 * (x : ℤ) := by
        push_cast at hφZ'
        simpa only [T, mul_assoc, mul_left_comm] using hφZ'
      have hσZ : 4 * (σ 1 x : ℤ) + 3 * (T * (b : ℤ)) =
          (σ 1 (3 ^ (k + 1)) : ℤ) * (σ 1 b : ℤ) + 3 * (x : ℤ) := by
        have hσZ' : (σ 1 (3 * x) : ℤ) + (m : ℤ) = (σ 1 m : ℤ) + 3 * (x : ℤ) := by
          exact_mod_cast hσ
        rw [hmZ, hmb, isMultiplicative_sigma.map_mul_of_coprime hxc,
          isMultiplicative_sigma.map_mul_of_coprime hbc, show σ 1 3 = 4 by decide] at hσZ'
        push_cast at hσZ'
        exact hσZ'
      have he : 8 * T * ((σ 1 b : ℤ) + b.totient - 2 * b) + (T - 1) * (σ 1 b : ℤ) =
          8 * ((σ 1 x : ℤ) + x.totient - 2 * x) + 2 * (T * (b : ℤ) - x) := by
        have hS : 2 * (σ 1 (3 ^ (k + 1)) : ℤ) = 9 * T - 1 := twice_sigma_three_pow_succ k
        linear_combination -4 * hφZ - 2 * hσZ - (σ 1 b : ℤ) * hS
      have hsmall := divisorExcess_one_or_two_of_omega_two hx
      have hbnd : 8 * T * ((σ 1 b : ℤ) + b.totient - 2 * b) + (T - 1) * (σ 1 b : ℤ) ≤ 24 := by omega
      cases k with
      | zero =>
          have hlen := length_prime_pow_mul (k := 1) Nat.prime_three hb0
          have hb4 : 4 ≤ b.primeFactorsList.length := by
            rw [hmb, hlen] at hm
            omega
          have he9 := nine_le_divisorExcess_of_odd_of_omega_ge_four hbo hb4
          norm_num [T] at hbnd
          omega
      | succ k =>
          have hT3 : (3 : ℤ) ≤ T := by
            dsimp only [T]
            rw [pow_succ']
            have h1 : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by decide)
            omega
          have hnon : 0 ≤ 8 * T * ((σ 1 b : ℤ) + b.totient - 2 * b) :=
            mul_nonneg (by omega) (excess_nonneg (Nat.pos_of_ne_zero hb0))
          have hσb : (b : ℤ) ≤ (σ 1 b : ℤ) := by exact_mod_cast self_le_sigma_one hb0
          have htb := mul_le_mul_of_nonneg_left hσb (show 0 ≤ T - 1 by omega)
          have hprod : (T - 1) * (b : ℤ) ≤ 24 := by omega
          have htwice := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ T - 1 by omega)
            (Int.natCast_nonneg b)
          have hb12 : (b : ℤ) ≤ 12 := by omega
          have hm108 : (m : ℤ) ≤ 108 := by nlinarith only [hmZ, hprod, hb12]
          have hm243 : 243 ≤ m :=
            le_trans (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hm) (odd_ge_pow_three hmo)
          omega

end DivisorExcessCase

open scoped ArithmeticFunction.sigma

private theorem length_mul_prime {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (p * n).primeFactorsList.length = 1 + n.primeFactorsList.length := by
  simpa only [Nat.primeFactorsList_prime hp, List.length_append, List.length_singleton] using
    (Nat.perm_primeFactorsList_mul hp.ne_zero hn).length_eq

private theorem prime_of_length_one {n : ℕ} (hlen : n.primeFactorsList.length = 1) :
    n.Prime := by
  have hn : n ≠ 0 := by rintro rfl; simp at hlen
  match h : n.primeFactorsList with
  | [p] =>
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])
    have he : n = p := by simpa [h] using (Nat.prod_primeFactorsList hn).symm
    rwa [he]
  | [] | _ :: _ :: _ => simp [h] at hlen

/-- A specified prime dividing a three-factor integer occurs once, twice, or three times. -/
private theorem three_factors_of_prime_dvd {p n : ℕ} (hp : p.Prime)
    (hn : n.primeFactorsList.length = 3) (hd : p ∣ n) :
    n = p ^ 3 ∨ (∃ q, q.Prime ∧ q ≠ p ∧ n = p ^ 2 * q) ∨
      (∃ a, ¬ p ∣ a ∧ a.primeFactorsList.length = 2 ∧ n = p * a) := by
  obtain ⟨a, rfl⟩ := hd
  have ha : a ≠ 0 := by rintro rfl; simp at hn
  rw [length_mul_prime hp ha] at hn
  by_cases hpa : p ∣ a
  · obtain ⟨q, rfl⟩ := hpa
    have hq0 : q ≠ 0 := by rintro rfl; simp at ha
    rw [length_mul_prime hp hq0] at hn
    have hq := prime_of_length_one (n := q) (by omega)
    rcases eq_or_ne q p with rfl | hqp
    · left
      ring
    · exact Or.inr (Or.inl ⟨q, hq, hqp, by ring⟩)
  · exact Or.inr (Or.inr ⟨a, hpa, by omega, rfl⟩)

private theorem two_not_dvd_three_factor_endpoint {n m : ℕ}
    (hn : n.primeFactorsList.length = 3) (hm : 5 ≤ m.primeFactorsList.length)
    (hg : n + 12 = m ∨ m + 12 = n)
    (hφ : n.totient + m = m.totient + n) (hσ : σ 1 n + m = σ 1 m + n) :
    ¬ 2 ∣ n := by
  intro h₂
  rcases three_factors_of_prime_dvd Nat.prime_two hn h₂ with h8 | ⟨p, hp, hp₂, he⟩ |
    ⟨a, ha₂, _, he⟩
  · change n = 8 at h8
    have hm20 : m = 20 := by omega
    subst m
    change 5 ≤ (2 * (2 * 5)).primeFactorsList.length at hm
    rw [length_mul_prime Nat.prime_two (by decide),
      length_mul_prime Nat.prime_two (by decide),
      Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at hm
    simp at hm
  · have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp₂)
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have he' : n = 4 * p := by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using he
    rw [he'] at hg hφ hσ
    exact EvenCase.no_four_times_prime_pair hp hpodd hm0 hg hφ hσ
  · obtain ⟨b, hb⟩ : 2 ∣ m := by omega
    rw [he, hb] at hg hφ hσ
    have hao : Odd a := Nat.odd_iff.mpr (by omega)
    have hbo : Odd b := Nat.odd_iff.mpr (by omega)
    exact DivisorExcessCase.no_two_mod_four_three_ge_five_pair hao hbo
      (he ▸ hn) (hb ▸ hm) hg hφ hσ

private theorem three_not_dvd_three_factor_endpoint {n m : ℕ}
    (hn : n.primeFactorsList.length = 3) (hm : 5 ≤ m.primeFactorsList.length)
    (hmo : Odd m) (hg : n + 12 = m ∨ m + 12 = n)
    (hφ : n.totient + m = m.totient + n) (hσ : σ 1 n + m = σ 1 m + n) :
    ¬ 3 ∣ n := by
  intro h₃
  rcases three_factors_of_prime_dvd Nat.prime_three hn h₃ with h27 | ⟨p, hp, hp₃, he⟩ |
    ⟨a, ha₃, hlen, he⟩
  · change n = 27 at h27
    rcases (show m = 15 ∨ m = 39 by omega) with rfl | rfl
    · change 5 ≤ (3 * 5).primeFactorsList.length at hm
      rw [length_mul_prime Nat.prime_three (by decide),
        Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at hm
      simp at hm
    · change 5 ≤ (3 * 13).primeFactorsList.length at hm
      rw [length_mul_prime Nat.prime_three (by decide),
        Nat.primeFactorsList_prime (by decide : Nat.Prime 13)] at hm
      simp at hm
  · obtain ⟨b, hb⟩ : 3 ∣ m := by omega
    have hbo : Odd b := (Nat.odd_mul.mp (hb ▸ hmo : Odd (3 * b))).2
    have he' : n = 9 * p := by simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using he
    rw [he', hb] at hg hφ
    exact DivisorExcessCase.no_nine_mul_prime_vs_ge_five hp hp₃ hbo (hb ▸ hm) hg hφ
  · rw [he] at hg hφ hσ
    exact DivisorExcessCase.no_three_mul_coprime_vs_ge_five ha₃ hlen hmo hm hg hφ hσ

private theorem coprime_six_of_not_dvd {n : ℕ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) :
    n.Coprime 6 :=
  ((Nat.prime_two.coprime_iff_not_dvd.mpr h₂).symm).mul_right
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm)

/-- Both endpoints of a three-versus-at-least-five pair are coprime to six. -/
private theorem pair_coprime_six {n m : ℕ} (hn : n.primeFactorsList.length = 3)
    (hm : 5 ≤ m.primeFactorsList.length) (hg : n + 12 = m ∨ m + 12 = n)
    (hφ : n.totient + m = m.totient + n) (hσ : σ 1 n + m = σ 1 m + n) :
    n.Coprime 6 ∧ m.Coprime 6 := by
  have hn₂ := two_not_dvd_three_factor_endpoint hn hm hg hφ hσ
  have hm₂ : ¬ 2 ∣ m := by omega
  have hmo : Odd m := Nat.odd_iff.mpr (by omega)
  have hn₃ := three_not_dvd_three_factor_endpoint hn hm hmo hg hφ hσ
  exact ⟨coprime_six_of_not_dvd hn₂ hn₃, coprime_six_of_not_dvd hm₂ (by omega)⟩

/-- The three-factor endpoint is the lower endpoint. -/
def H1 : Prop :=
  ∀ n : ℕ, OeisA56777.A n →
    n.primeFactorsList.length = 3 → 5 ≤ (n + 12).primeFactorsList.length →
    n.Coprime 6 →
    (¬ Squarefree n ∨ ¬ Squarefree (n + 12)) →
    1 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card →
    1 ≤ ((n + 12).primeFactors.filter fun p =>
      p ≠ 2 ∧ Odd ((n + 12).factorization p)).card →
    ((n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card ≤ 2 ∨
      ((n + 12).primeFactors.filter fun p =>
        p ≠ 2 ∧ Odd ((n + 12).factorization p)).card ≤ 2) →
    False

/-- The three-factor endpoint is the upper endpoint. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA56777.A n →
    (n + 12).primeFactorsList.length = 3 → 5 ≤ n.primeFactorsList.length →
    n.Coprime 6 →
    (¬ Squarefree n ∨ ¬ Squarefree (n + 12)) →
    1 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card →
    1 ≤ ((n + 12).primeFactors.filter fun p =>
      p ≠ 2 ∧ Odd ((n + 12).factorization p)).card →
    ((n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card ≤ 2 ∨
      ((n + 12).primeFactors.filter fun p =>
        p ≠ 2 ∧ Odd ((n + 12).factorization p)).card ≤ 2) →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.H2 := by
  intro hLower hUpper n ha hcounts hsf hodd₁ hodd₂ hsupport
  have hφ := ha.2.2.1
  have hσ := ha.2.2.2
  rcases hcounts with ⟨hn, hm⟩ | ⟨hn, hm⟩
  · have hcop := pair_coprime_six hn hm (Or.inl rfl) (by omega) (by omega)
    exact hLower n ha hn hm hcop.1 hsf hodd₁ hodd₂ hsupport
  · have hcop := pair_coprime_six hn hm (Or.inr rfl) (by omega) (by omega)
    exact hUpper n ha hn hm hcop.2 hsf hodd₁ hodd₂ hsupport

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R3
