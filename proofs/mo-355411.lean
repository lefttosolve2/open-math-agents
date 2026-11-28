import OMAStatements.S_mo_355411
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Sketch: the numbers counted are x = p y with y coprime to P, the product of the primes below p. Write the
-- indicator of gcd(x, P) = 1 as the sum of the Moebius function over the common divisors of x and P (mu * zeta = 1),
-- swap the sums, and use that p d divides x exactly when p and d do (p is coprime to every divisor d of P).
-- The multiples of p d in [1, M] number M / (p d) (Nat.card_multiples').

namespace OMA.MoebiusLeastPrime
open OMA.S_mo_355411

open ArithmeticFunction Finset in
theorem count_eq : ∀ M p : ℕ, p.Prime → (count M p : ℤ) = closedForm M p := by
  intro M p hp
  set P := primeProduct p with hPdef
  have hP0 : P ≠ 0 := by
    rw [hPdef, primeProduct]
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => (Finset.mem_filter.mp hq).2.ne_zero)
  have hcopP : Nat.Coprime p P := by
    rw [hPdef, primeProduct, Nat.coprime_prod_right_iff]
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hlt := Finset.mem_range.mp hq'.1
    exact (Nat.coprime_primes hp hq'.2).mpr (by omega)
  have hcond : ∀ x, (∀ q ∈ smallerPrimes p, ¬ q ∣ x) ↔ Nat.gcd x P = 1 := by
    intro x
    rw [← Nat.coprime_iff_gcd_eq_one, hPdef, primeProduct, Nat.coprime_prod_right_iff]
    refine forall₂_congr (fun q hq => ?_)
    have hqp := (Finset.mem_filter.mp hq).2
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp]
  have hmu : ∀ x, (if Nat.gcd x P = 1 then (1:ℤ) else 0) =
      ∑ d ∈ P.divisors, if d ∣ x then moebius d else 0 := by
    intro x
    rw [← Finset.sum_filter]
    have hg0 : Nat.gcd x P ≠ 0 := fun h => hP0 (Nat.eq_zero_of_gcd_eq_zero_right h)
    have : P.divisors.filter (· ∣ x) = (Nat.gcd x P).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, hg0⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hP0⟩, h1⟩
    rw [this, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  have step1 : ∀ x ∈ range (M+1),
      (if (x ≠ 0 ∧ p ∣ x ∧ ∀ q ∈ smallerPrimes p, ¬ q ∣ x) then (1:ℤ) else 0)
        = ∑ d ∈ P.divisors, if (x ≠ 0 ∧ p * d ∣ x) then moebius d else 0 := by
    intro x _
    have hiff : ∀ d ∈ P.divisors, (x ≠ 0 ∧ p * d ∣ x) ↔ ((x ≠ 0 ∧ p ∣ x) ∧ d ∣ x) := by
      intro d hd
      have hcd : Nat.Coprime p d := hcopP.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨⟨h0, dvd_trans (dvd_mul_right p d) h⟩, dvd_trans (dvd_mul_left d p) h⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨h0, hcd.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [Finset.sum_congr rfl (fun d hd => if_congr (hiff d hd) rfl rfl)]
    by_cases h : x ≠ 0 ∧ p ∣ x
    · have h' := hmu x
      simp only [hcond x]
      simp only [h, true_and, ne_eq, not_false_eq_true] at h' ⊢
      exact h'
    · have h2 : ¬ (x ≠ 0 ∧ p ∣ x ∧ ∀ q ∈ smallerPrimes p, ¬ q ∣ x) := fun h3 => h ⟨h3.1, h3.2.1⟩
      rw [if_neg h2]
      symm
      exact Finset.sum_eq_zero (fun d _ => if_neg (fun h3 => h h3.1))
  unfold count closedForm
  rw [← hPdef]
  rw [Finset.natCast_card_filter, Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  exact_mod_cast Nat.card_multiples' M (p * d)

end OMA.MoebiusLeastPrime

theorem OMA.solution : type_of% @OMA.S_mo_355411.main := OMA.MoebiusLeastPrime.count_eq
