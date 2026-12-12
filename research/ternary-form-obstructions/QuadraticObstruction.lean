import LowerPrimeWindow
import SmoothTrialDensity
import CompressedSieve
import DyadicPowerInversion
import ResidualPrimePool

namespace TernaryObstructions
open Finset

private theorem square_cutoff {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P)
    (t : ℕ) (ht : 1≤t) (long : 3840*P.card < 2^(16*t)) :
    n < 125*((4*2^(8*t)+2*2^(16*t)+1)*primorial (2*2^(8*t)+1))^2 := by
  classical
  let M := 2^(8*t)
  let L := 2^(16*t)
  let Q := P.filter fun p => p≤M
  let W := P.filter fun p => M<p ∧ p≤L
  have sub : Q ⊆ Icc 1 M := fun p hp => mem_Icc.mpr
    ⟨(h.1 p (mem_filter.mp hp).1).1.one_le,(mem_filter.mp hp).2⟩
  have sm : Q.card≤M := by simpa using card_le_card sub
  by_contra! huge
  have upper := primorial_mono (show 2*Q.card+1≤2*M+1 by omega)
  have lhs : radius Q.card≤(4*M+1)*primorial (2*M+1) := Nat.mul_le_mul (by omega) upper
  have rhs := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 (primorial_mono (show M≤2*M+1 by omega)))
  have inc := interval_incidence h M L ((Nat.mul_le_mul_left 125 (Nat.pow_le_pow_left
    (show radius Q.card+2*primorial M*L ≤ (4*M+2*L+1)*primorial (2*M+1) by
      convert Nat.add_le_add lhs rhs using 1;ring) 2)).trans huge)
  have gap := smooth_floor_gap t ht (lower_prime_window t ht) W
    (fun p hp => ⟨(h.1 p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2.1⟩)
  have i : 2*(L:ℝ)≤2*(P.card:ℝ)+2*((∑ p∈W,L/p:ℕ):ℝ) := by exact_mod_cast inc
  have l : 3840*(P.card:ℝ)<(L:ℝ) := by exact_mod_cast long
  have e : (L:ℝ)=(2:ℝ)^(16*t) := by dsimp [L];norm_cast
  change ((∑ p∈W,L/p:ℕ):ℝ) ≤ (1-1/64/60)*(2:ℝ)^(16*t) at gap
  rw [←e] at gap
  linarith

/-- A square-logarithmic lower bound on the number of distinct obstruction
primes that actually occur in the eligible residuals of an exception. -/
theorem actual_prime_count_quadratic {n : ℕ} (hn : n%8=7)
    (bad : ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) :
    (Real.log n)^2/16106127360 - 1 ≤ ((oddValuationPrimes n).card:ℝ) := by
  have double := (doubly_obstructs_iff_nonrepresentation hn).2 bad
  have inv := dyadic_sieve_ratio (A:=8) (B:=16) (C:=3840) (X:=2) (Y:=1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (square_cutoff double)
  norm_num at inv
  linarith

end TernaryObstructions
