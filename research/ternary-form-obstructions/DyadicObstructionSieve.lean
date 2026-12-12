import CompressedSieve
import PrimeReciprocalWindow
import DyadicPowerInversion
import ResidualPrimePool

open Finset
namespace TernaryObstructions

/-- Eliminating primes through M in a sufficiently long progression suffices if
the reciprocal mass of the primes still smaller than its length is small. -/
theorem size_of_reciprocal_window {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) (M L : ℕ)
    (budget : 2*(P.card:ℝ) + 2*L*(∑ p∈(Nat.primesLE L).filter (fun p => M<p), (1:ℝ)/p) < 2*L) :
    n < 125*((4*M+2*L+1)*primorial (2*M+1))^2 := by
  classical
  let Q := P.filter fun p => p≤M
  let W := P.filter fun p => M<p ∧ p≤L
  let all := (Nat.primesLE L).filter fun p => M<p
  have sub : Q ⊆ Icc 1 M := fun p hp => mem_Icc.mpr
    ⟨(h.1 p (mem_filter.mp hp).1).1.one_le,(mem_filter.mp hp).2⟩
  have sm : Q.card≤M := by simpa using card_le_card sub
  have ws : W ⊆ all := by
    intro p hp
    obtain ⟨inP,gt,le⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,(h.1 p inP).1⟩,gt⟩
  by_contra! huge
  have upper := primorial_mono (show 2*Q.card+1≤2*M+1 by omega)
  have left : radius Q.card≤(4*M+1)*primorial (2*M+1) := Nat.mul_le_mul (by omega) upper
  have right := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 (primorial_mono
    (show M≤2*M+1 by omega)))
  have bound := interval_incidence h M L ((Nat.mul_le_mul_left 125 (Nat.pow_le_pow_left
    (show radius Q.card+2*primorial M*L ≤ (4*M+2*L+1)*primorial (2*M+1) by
      convert Nat.add_le_add left right using 1; ring) 2)).trans huge)
  have cap : ((∑ p∈W,L/p : ℕ) : ℝ) ≤ (L:ℝ) * ∑ p∈all, (1:ℝ)/p := calc
    _ = ∑ p∈W,((L/p : ℕ):ℝ) := by push_cast; rfl
    _ ≤ ∑ p∈W,(L:ℝ)/p := sum_le_sum fun _ _ => Nat.cast_div_le
    _ ≤ ∑ p∈all,(L:ℝ)/p := sum_le_sum_of_subset_of_nonneg ws (fun _ _ _ => by positivity)
    _ = _ := by simp [mul_sum,div_eq_mul_inv]
  have b : 2*(L:ℝ) ≤ 2*(P.card:ℝ)+2*((∑ p∈W,L/p : ℕ):ℝ) := by exact_mod_cast bound
  change 2*(P.card:ℝ)+2*L*(∑ p∈all,(1:ℝ)/p)<2*L at budget
  linarith

/-- A cutoff of 2^(4t) suffices for 2^(6t) trials. -/
theorem three_halves_cutoff {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P)
    (t : ℕ) (ht : 1≤t) (long : 10*P.card<2^(6*t)) :
    n < 125*((4*2^(4*t)+2*2^(6*t)+1)*primorial (2*2^(4*t)+1))^2 := by
  apply size_of_reciprocal_window h
  have long' : 10*(P.card:ℝ) < ((2^(6*t):ℕ):ℝ) := by exact_mod_cast long
  have e := mul_le_mul_of_nonneg_left (dyadic_prime_window_three_halves t ht)
    (by positivity : 0≤(2:ℝ)*((2^(6*t):ℕ):ℝ))
  linarith

/-- A cutoff of 2^(10t) suffices for 2^(16t) trials. -/
theorem eight_fifths_cutoff {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P)
    (t : ℕ) (ht : 1≤t) (long : 50*P.card<2^(16*t)) :
    n < 125*((4*2^(10*t)+2*2^(16*t)+1)*primorial (2*2^(10*t)+1))^2 := by
  apply size_of_reciprocal_window h
  have long' : 50*(P.card:ℝ) < ((2^(16*t):ℕ):ℝ) := by exact_mod_cast long
  have e := mul_le_mul_of_nonneg_left (dyadic_prime_window_eight_fifths t ht)
    (by positivity : 0≤(2:ℝ)*((2^(16*t):ℕ):ℝ))
  linarith

/-- Distinct prime obstructions must grow at least as a power of the logarithm,
with explicit constants that favor different input ranges. -/
theorem obstruction_power_lower_bounds {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) :
    Real.log n * √(Real.log n) / 14482 - 1 ≤ (P.card:ℝ) ∧
    (Real.log n) ^ ((8:ℝ)/5) / 104857600 - 1 ≤ (P.card:ℝ) :=
  ⟨dyadic_sieve_card_lower (three_halves_cutoff h),
    dyadic_sieve_eight_fifths_lower (eight_fifths_cutoff h)⟩

/-- Every exception for the ternary form has this many distinct primes appearing
to odd valuation in at least one eligible residual. -/
theorem actual_prime_count_eight_fifths {n : ℕ} (hn : n%8=7)
    (bad : ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) :
    (Real.log n) ^ ((8:ℝ)/5) / 104857600 - 1 ≤ ((oddValuationPrimes n).card:ℝ) :=
  (obstruction_power_lower_bounds ((doubly_obstructs_iff_nonrepresentation hn).2 bad)).2

end TernaryObstructions
