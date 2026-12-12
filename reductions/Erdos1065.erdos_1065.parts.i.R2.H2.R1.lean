import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R2
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-
# Rough cofactors and Liouville parity for Erdős 1065(i)

Dirichlet's theorem supplies arbitrarily large q surviving any fixed sieve
with 2q+1 prime. The first remaining issue is the size of the least such
cofactor, allowing k up to 1 + floor(log₂ y) in 2^k q+1.
Inside (y,y³] every survivor is a prime or a product of two primes.
Consequently the Liouville sum determines the exact number of prime
cofactors. A one-sided bound by half the mass guarantees at least one
quarter are prime. Both estimates are left open.
-/

namespace RoughCofactors

/-- Choosing p congruent to -1 modulo twice y! ensures that q = (p - 1) / 2
has no prime divisor at most y, because y! divides q + 1. -/
theorem fixed_sieve (y N : ℕ) : ∃ q : ℕ, N < q ∧ y < q.minFac ∧ (2*q+1).Prime := by
  have : NeZero (2 * y.factorial) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.factorial_pos y))⟩
  obtain ⟨p, hp, hpprime, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (a := (-1 : ZMod (2 * y.factorial))) isUnit_one.neg (2 * N + 5)
  have hdiv : 2 * y.factorial ∣ p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hmod, neg_add_cancel]
  obtain ⟨k, hk⟩ := hdiv
  rw [Nat.mul_assoc] at hk
  let q := y.factorial * k - 1
  have hq : q + 1 = y.factorial * k := by omega
  have hpq : 2 * q + 1 = p := by omega
  refine ⟨q, by omega, ?_, by rwa [hpq]⟩
  apply Nat.lt_of_not_ge
  intro hsmall
  have hd : q.minFac ∣ q + 1 := by
    rw [hq]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial (Nat.minFac_pos q) hsmall) k
  exact (Nat.minFac_prime (by omega : q ≠ 1)).not_dvd_one
    ((Nat.dvd_add_right (Nat.minFac_dvd q)).mp hd)

open ArithmeticFunction

/-- Removing the least prime factor leaves a prime. Otherwise all three
factors would be larger than y, contradicting the cubic upper bound. -/
theorem composite_sign {q y : ℕ} (hy : 1 ≤ y) (hq : y < q) (hm : y < q.minFac)
    (hu : q ≤ y^3) (hn : ¬q.Prime) : ArithmeticFunction.liouville q = 1 := by
  let r := q / q.minFac
  have hmul : r * q.minFac = q := Nat.div_mul_cancel (Nat.minFac_dvd q)
  have hp := Nat.minFac_prime (by omega : q ≠ 1)
  have hr : 1 < r :=
    lt_of_le_of_lt hy (hm.trans_le (Nat.minFac_le_div (by omega) hn))
  have hrp : r.Prime := by
    by_contra hcomp
    have hdiv : r ∣ q := ⟨q.minFac, hmul.symm⟩
    have hle : q.minFac ≤ r.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
        ((Nat.minFac_dvd r).trans hdiv)
    have hcube : q.minFac ^ 3 ≤ q := calc
      q.minFac ^ 3 = q.minFac ^ 2 * q.minFac := by rw [pow_succ]
      _ ≤ r * q.minFac := Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hcomp))
      _ = q := hmul
    exact (Nat.not_lt_of_ge (hcube.trans hu)) (Nat.pow_lt_pow_left hm (by decide))
  rw [← hmul, liouville_apply_mul, liouville_apply hrp.ne_zero, liouville_apply hp.ne_zero,
    cardFactors_apply_prime hrp, cardFactors_apply_prime hp]
  decide

end RoughCofactors

open RoughCofactors

namespace OMA.R_Erdos1065_erdos_1065_parts_i_R2_H2_R1
open ArithmeticFunction

/-- We sieve the cofactor, allowing a logarithmic range of powers of two. -/
private def eligible (y q : ℕ) : Prop :=
  y < q ∧ y < q.minFac ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1 + Nat.log 2 y ∧ (2^k*q+1).Prime

theorem exists_eligible (y : ℕ) : ∃ q, eligible y q := by
  obtain ⟨q,hq,hm,hp⟩ := fixed_sieve y y
  exact ⟨q,hq,hm,1,le_rfl,by omega,by simpa using hp⟩

private noncomputable def first (y : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_eligible y)

private noncomputable def window (y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc y (y^3)).filter (eligible y)

/-- A least-sifted-value problem. The unrestricted candidate set is
nonempty unconditionally for every y, by Dirichlet's theorem above. -/
def H1 : Prop := ∀ M : ℕ, ∃ y : ℕ, M ≤ y ∧ first y ≤ y^3

/-- A one-sided parity bound, with a margin of half the mass.
No asymptotic formula or cancellation to little-oh is required. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ y : ℕ, M ≤ y →
    2 * (∑ q ∈ window y, liouville q) ≤ ((window y).card : ℤ)

/-- A version of the first estimate without the least-value notation. -/
theorem h1_iff : H1 ↔ ∀ M : ℕ, ∃ y q : ℕ, M ≤ y ∧ y < q ∧ q ≤ y^3 ∧
    y < q.minFac ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1 + Nat.log 2 y ∧ (2^k*q+1).Prime := by
  classical
  constructor
  · intro h M
    obtain ⟨y,hy,hw⟩ := h M
    have he : eligible y (first y) := Nat.find_spec (exists_eligible y)
    exact ⟨y,first y,hy,he.1,hw,he.2⟩
  · intro h M
    obtain ⟨y,q,hy,hq,hw,hmin,hk⟩ := h M
    have he : eligible y q := ⟨hq,hmin,hk⟩
    exact ⟨y,hy,(Nat.find_min' (exists_eligible y) he).trans hw⟩

/-- Exact count, including the diagonal case q = r². -/
theorem parity_identity (y : ℕ) (hy : 1 ≤ y) :
    (∑ q ∈ window y, liouville q) + 2 * (((window y).filter Nat.Prime).card : ℤ) =
    ((window y).card : ℤ) := by
  classical
  have hsum : (∑ q ∈ window y, (liouville q + 2 * (if q.Prime then (1:ℤ) else 0))) =
      ∑ _q ∈ window y, (1 : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro q hq
    obtain ⟨hwin,h⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,hu⟩ := Finset.mem_Ioc.mp hwin
    by_cases hp : q.Prime
    · rw [if_pos hp, liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
      decide
    · rw [if_neg hp, composite_sign hy hlo h.2.1 hu hp]
      decide
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simpa only [Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one] using hsum

/-- The parity estimate implies a quantitative lower bound at each scale. -/
theorem quarter_bound (y : ℕ) (hy : 1 ≤ y)
    (hb : 2 * (∑ q ∈ window y, liouville q) ≤ ((window y).card : ℤ)) :
    (window y).card ≤ 4 * ((window y).filter Nat.Prime).card := by
  have hid := parity_identity y hy
  omega

theorem main : H1 → H2 → OMA.R_Erdos1065_erdos_1065_parts_i_R2.H2 := by
  classical
  rintro h1 ⟨M,h2⟩ p _
  obtain ⟨y,hy,hfirst⟩ := h1 (M+p+1)
  have he : eligible y (first y) := Nat.find_spec (exists_eligible y)
  have hv : (window y).Nonempty :=
    ⟨first y, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨he.1,hfirst⟩,he⟩⟩
  have hpos := Finset.card_pos.mpr hv
  have hb := h2 y (by omega)
  have hquarter := quarter_bound y (by omega) hb
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < ((window y).filter Nat.Prime).card by omega)
  obtain ⟨hw,hprime⟩ := Finset.mem_filter.mp hq
  obtain ⟨hlo,_,k,_,_,hp⟩ := (Finset.mem_filter.mp hw).2
  have hle := Nat.le_mul_of_pos_left q (show 0 < 2^k by positivity)
  exact ⟨2^k*q+1,⟨q,k,hp,hprime,rfl⟩,by omega⟩

end OMA.R_Erdos1065_erdos_1065_parts_i_R2_H2_R1
