import OMAReductions.R_mo_342609_R2

/-!
The normalized balance determines the odd part's divisor sum modulo eight.
For a positive exponent of two, its divisor sum has valuation exactly one
at two. The geometric factorization then gives one prime with an odd
exponent, and both that prime and its exponent are 1 modulo 4.
-/

namespace OMA.R_mo_342609_R2_H1_R1

open ArithmeticFunction Finset OMA.R_mo_342609_R2

private theorem odd_factor {u p : ℕ} (hu : Odd u) (hp : p ∈ u.primeFactors) : Odd p := by
  by_contra h
  exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr
    (dvd_trans (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)) (Nat.dvd_of_mem_primeFactors hp)))

private theorem four_dvd_totient {u : ℕ} (hu : Odd u) (hn : 3 ≤ u.primeFactors.card) :
    4 ∣ u.totient := by
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp (show 1 < u.primeFactors.card by omega)
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have hcop := (Nat.coprime_primes pp qp).mpr hpq
  have hd := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
  rw [Nat.totient_mul hcop, show 4 = 2 * 2 by decide]
  have hp2 : 2 < p := by have := pp.two_le; have := Nat.odd_iff.mp (odd_factor hu hp); omega
  have hq2 : 2 < q := by have := qp.two_le; have := Nat.odd_iff.mp (odd_factor hu hq); omega
  exact Nat.mul_dvd_mul ((Nat.totient_even hp2).two_dvd) ((Nat.totient_even hq2).two_dvd)

private theorem geom_mod_four {p e : ℕ} (hp : Odd p) (he : Odd e)
    (hs : (∑ i ∈ range (e + 1), p ^ i) % 4 = 2) : p % 4 = 1 ∧ e % 4 = 1 := by
  have hcast : (∑ i ∈ range (e + 1), (p : ZMod 4) ^ i) = 2 := by
    simpa using (ZMod.natCast_eq_natCast_iff' _ 2 4).mpr hs
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp; omega
  rcases hp4 with hp4 | hp4
  · have hpz := (ZMod.natCast_eq_natCast_iff' p 1 4).mpr hp4
    rw [hpz] at hcast
    simp at hcast
    have hm := (ZMod.natCast_eq_natCast_iff' (e + 1) 2 4).mp (by simpa using hcast)
    exact ⟨hp4, by omega⟩
  · have hpz : (p : ZMod 4) = 3 := (ZMod.natCast_eq_natCast_iff' p 3 4).mpr hp4
    have pairs (k : ℕ) : (∑ i ∈ range (2 * k), (3 : ZMod 4) ^ i) = 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
          zero_add, pow_succ]
        calc
          (3 : ZMod 4) ^ (2 * k) + 3 ^ (2 * k) * 3 = 3 ^ (2 * k) * (1 + 3) := by ring
          _ = 0 := by rw [show (1 + 3 : ZMod 4) = 0 by decide, mul_zero]
    obtain ⟨k, hk⟩ := he
    rw [hpz, show e + 1 = 2 * (k + 1) by omega, pairs] at hcast
    exact ((by decide : (0 : ZMod 4) ≠ 2) hcast).elim

private theorem unique_odd_exponent {u : ℕ} (hu : Odd u) (hs : sigma 1 u % 4 = 2) :
    ∃ p ∈ u.primeFactors, p % 4 = 1 ∧ u.factorization p % 4 = 1 ∧
      ∀ q ∈ u.primeFactors, q ≠ p → Even (u.factorization q) := by
  have hu0 : u ≠ 0 := by have := Nat.odd_iff.mp hu; omega
  let g := fun p : ℕ => ∑ j ∈ range (u.factorization p + 1), p ^ j
  have product : sigma 1 u = ∏ p ∈ u.primeFactors, g p :=
    (sigma_one_apply u).trans (Nat.sum_divisors hu0)
  have parity (p : ℕ) (hp : p ∈ u.primeFactors) : g p % 2 = (u.factorization p + 1) % 2 :=
    odd_geom_mod p (odd_factor hu hp) _
  have someOdd : ∃ p ∈ u.primeFactors, Odd (u.factorization p) := by
    by_contra! noneOdd
    have hodd : Odd (∏ p ∈ u.primeFactors, g p) := by
      apply Finset.prod_induction g Odd (fun _ _ hx hy => hx.mul hy) odd_one
      intro p hp
      apply Nat.odd_iff.mpr
      rw [parity p hp]
      have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (noneOdd p hp))
      omega
    rw [← product] at hodd
    have := Nat.odd_iff.mp hodd
    omega
  obtain ⟨p, hp, hpo⟩ := someOdd
  have hp2 : g p % 2 = 0 := by rw [parity p hp]; have := Nat.odd_iff.mp hpo; omega
  let r := ∏ q ∈ u.primeFactors.erase p, g q
  have hprod : sigma 1 u = g p * r := product.trans (mul_prod_erase _ _ hp).symm
  have hp4 : g p % 4 = 2 := by
    have hp4lt := Nat.mod_lt (g p) (by decide : 0 < 4)
    have hp4ne : g p % 4 ≠ 0 := by
      intro hz
      rw [hprod, Nat.mul_mod, hz, zero_mul, Nat.zero_mod] at hs
      omega
    omega
  have hr : ¬ 2 ∣ r := by
    intro hd
    have hpg : 2 ∣ g p := Nat.dvd_of_mod_eq_zero hp2
    have hb : 4 ∣ sigma 1 u := by rw [hprod, show 4 = 2 * 2 by decide]; exact Nat.mul_dvd_mul hpg hd
    have := Nat.mod_eq_zero_of_dvd hb
    omega
  obtain ⟨p4, e4⟩ := geom_mod_four (odd_factor hu hp) hpo hp4
  refine ⟨p, hp, p4, e4, ?_⟩
  intro q hq hqp
  by_contra hqe
  have hqo := Nat.not_even_iff_odd.mp hqe
  have hgq : 2 ∣ g q := by
    apply Nat.dvd_of_mod_eq_zero
    rw [parity q hq]
    have := Nat.odd_iff.mp hqo
    omega
  exact hr (dvd_trans hgq (dvd_prod_of_mem g (mem_erase.mpr ⟨hqp, hq⟩)))

private theorem pow_divisor_sum {u a : ℕ} (hphi : 4 ∣ u.totient) (hu : Odd u)
    (he : (2 ^ (a + 1) - 1) * sigma 1 u + 2 = 2 ^ (a + 1) * (u + u.totient)) :
    sigma 1 u % 8 = if a = 0 then (2 * (u - 1)) % 8 else if a = 1 then 6 else 2 := by
  obtain ⟨k, hk⟩ := hphi
  have hu2 := Nat.odd_iff.mp hu
  by_cases ha0 : a = 0
  · subst a
    simp only [Nat.zero_add, pow_one, Nat.reduceSub, one_mul, if_true] at he ⊢
    rw [hk] at he
    have hh : sigma 1 u = 2 * (u - 1) + 8 * k := by omega
    rw [hh, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
  by_cases ha1 : a = 1
  · subst a
    change 3 * sigma 1 u + 2 = 4 * (u + u.totient) at he
    change sigma 1 u % 8 = 6
    have hR : (4 * (u + u.totient)) % 8 = 4 := by rw [hk]; omega
    have hm : (3 * sigma 1 u + 2) % 8 = 4 := by rw [he, hR]
    omega
  · simp only [ha0, ha1, if_false]
    let t := 2 ^ (a - 2)
    have hT : 2 ^ (a + 1) = 8 * t := by
      rw [show a + 1 = 3 + (a - 2) by omega, pow_add]
      rfl
    rw [hT] at he
    have ht : 0 < t := by dsimp [t]; positivity
    have hcoeff : (8 * t - 1) % 8 = 7 := by omega
    have hm := congrArg (fun n : ℕ => n % 8) he
    change ((8 * t - 1) * sigma 1 u + 2) % 8 = (8 * t * (u + u.totient)) % 8 at hm
    rw [Nat.mul_assoc, Nat.mul_mod_right] at hm
    simp only [Nat.add_mod, Nat.mul_mod, hcoeff, Nat.reduceMod, Nat.mod_mod] at hm
    omega

/-- The odd-kernel balance when the exponent of two vanishes. -/
def H1 : Prop := ∀ u : ℕ, Odd u → 3 ≤ u.primeFactors.card →
  sigma 1 u % 8 = (2 * (u - 1)) % 8 →
  sigma 1 u + 2 ≠ 2 * (u + u.totient)

/-- For a positive exponent of two, only one prime exponent can be odd. -/
def H2 : Prop := ∀ u a : ℕ, Odd u → 3 ≤ u.primeFactors.card → 0 < a →
  sigma 1 u % 8 = (if a = 1 then 6 else 2) →
  (∃ p ∈ u.primeFactors, p % 4 = 1 ∧ u.factorization p % 4 = 1 ∧
    ∀ q ∈ u.primeFactors, q ≠ p → Even (u.factorization q)) →
  (2 ^ (a + 1) - 1) * sigma 1 u + 2 ≠ 2 ^ (a + 1) * (u + u.totient)

theorem main : H1 → H2 → OMA.R_mo_342609_R2.H1 := by
  intro oddKernel evenKernel u a hu hn he
  have hs := pow_divisor_sum (four_dvd_totient hu hn) hu he
  by_cases ha : a = 0
  · subst a
    exact oddKernel u hu hn (by simpa using hs) (by simpa using he)
  have hs8 : sigma 1 u % 8 = (if a = 1 then 6 else 2) := by simpa only [ha, if_false] using hs
  have hs4 : sigma 1 u % 4 = 2 := by
    by_cases h : a = 1 <;> simp only [h, if_true, if_false] at hs8 <;> omega
  exact evenKernel u a hu hn (by omega) hs8 (unique_odd_exponent hu hs4) he

end OMA.R_mo_342609_R2_H1_R1
