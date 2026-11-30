import OMAReductions.R_oeis_a056777_R1

/-! # The sparse endpoint of a simultaneous shift by twelve

For a composite candidate the two totients cannot be 2 modulo 4. On odd inputs this follows
from equality of the cototients of two prime powers; on twice-odd inputs the shift in sigma
violates a prime-power congruence modulo 4. Thus exactly one endpoint has totient valuation
two at 2. Express that condition directly in the endpoint's prime factorization. In particular
the sparse endpoint has at most two odd prime factors, fewer if it is divisible by 4. -/

namespace OMA.R_oeis_a056777_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  let weight := fun value : ℕ => value.factorization 2 - 1 +
    ∑ prime ∈ value.primeFactors.erase 2, (prime - 1).factorization 2
  ∀ start : ℕ, 1 < start → ¬ start.Prime → (¬ ∃ left right : ℕ, left.Prime ∧ right.Prime ∧ start = left * right) →
    weight start = 2 → 3 ≤ weight (start + 12) →
    (start + 12).totient = start.totient + 12 → σ 1 (start + 12) = σ 1 start + 12 → False

def H2 : Prop :=
  let weight := fun value : ℕ => value.factorization 2 - 1 +
    ∑ prime ∈ value.primeFactors.erase 2, (prime - 1).factorization 2
  ∀ start : ℕ, 1 < start → ¬ start.Prime → (¬ ∃ left right : ℕ, left.Prime ∧ right.Prime ∧ start = left * right) →
    weight (start + 12) = 2 → 3 ≤ weight start →
    (start + 12).totient = start.totient + 12 → σ 1 (start + 12) = σ 1 start + 12 → False

theorem odd_power_of_low_totient {value : ℕ} (large : 1 < value) (odd : ¬ 2 ∣ value)
    (low : ¬ 4 ∣ value.totient) : ∃ prime exponent : ℕ, prime.Prime ∧ prime % 4 = 3 ∧ value = prime ^ (exponent + 1) := by
  let prime := value.minFac
  have primeP : prime.Prime := Nat.minFac_prime (by omega)
  have primeDiv : prime ∣ value := Nat.minFac_dvd _
  have oddDiv {factor : ℕ} (divides : factor ∣ value) : ¬ 2 ∣ factor := fun even => odd (even.trans divides)
  have evenSub {factor : ℕ} (isPrime : factor.Prime) (divides : factor ∣ value) : 2 ∣ factor - 1 := by
    have largeFactor := isPrime.two_le; have notEven := oddDiv divides; omega
  have divisor := Nat.totient_dvd_of_dvd primeDiv
  rw [Nat.totient_prime primeP] at divisor
  have residue : prime % 4 = 3 := by
    have notFour : ¬ 4 ∣ prime - 1 := fun multiple => low (multiple.trans divisor)
    have even := evenSub primeP primeDiv; have positive := primeP.two_le; omega
  have unique {factor : ℕ} (factorP : factor.Prime) (factorDiv : factor ∣ value) : factor = prime := by
    by_contra different
    have coprime := (Nat.coprime_primes factorP primeP).mpr different
    have divides := Nat.totient_dvd_of_dvd (coprime.mul_dvd_of_dvd_of_dvd factorDiv primeDiv)
    rw [Nat.totient_mul coprime, Nat.totient_prime factorP, Nat.totient_prime primeP] at divides
    exact low ((Nat.mul_dvd_mul (evenSub factorP factorDiv) (evenSub primeP primeDiv)).trans divides)
  have power := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : value ≠ 0) unique
  cases expEq : value.primeFactorsList.length with
  | zero => rw [expEq, pow_zero] at power; omega
  | succ earlier => exact ⟨prime, earlier, primeP, residue, by simpa [expEq] using power⟩

theorem prime_power_cototient {prime : ℕ} (isPrime : prime.Prime) (exponent : ℕ) :
    (prime ^ (exponent + 1)).totient + prime ^ exponent = prime ^ (exponent + 1) := by
  rw [Nat.totient_prime_pow_succ isPrime, pow_succ]
  have positive := isPrime.pos
  calc
    _ = prime ^ exponent * (prime - 1 + 1) := by ring
    _ = _ := by rw [show prime - 1 + 1 = prime by omega]

theorem prime_power_sigma_mod {prime : ℕ} (isPrime : prime.Prime) (residue : prime % 4 = 3) (exponent : ℕ) :
    prime ^ exponent + 2 * σ 1 (prime ^ exponent) ≡ 3 [MOD 4] := by
  rw [sigma_one_apply_prime_pow isPrime]
  have coefficient : 3 * prime ≡ 1 [MOD 4] := by change (3 * prime) % 4 = 1; rw [Nat.mul_mod, residue]
  induction exponent with
  | zero => simp [Nat.ModEq]
  | succ earlier induction =>
    rw [sum_range_succ]
    have next : 3 * prime ^ (earlier + 1) ≡ prime ^ earlier [MOD 4] := by
      simpa only [pow_succ, one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using coefficient.mul_right (prime ^ earlier)
    calc
      _ = 2 * (∑ index ∈ range (earlier + 1), prime ^ index) + 3 * prime ^ (earlier + 1) := by ring
      _ ≡ 2 * (∑ index ∈ range (earlier + 1), prime ^ index) + prime ^ earlier [MOD 4] := next.add_left _
      _ = _ := Nat.add_comm _ _
      _ ≡ 3 [MOD 4] := induction

theorem odd_low_impossible {start : ℕ} (large : 1 < start) (notPrime : ¬ start.Prime) (odd : ¬ 2 ∣ start)
    (low : ¬ 4 ∣ start.totient) (shift : (start + 12).totient = start.totient + 12) : False := by
  obtain ⟨left, leftExp, leftPrime, _, leftEq⟩ := odd_power_of_low_totient large odd low
  obtain ⟨right, rightExp, rightPrime, _, rightEq⟩ := odd_power_of_low_totient
    (show 1 < start + 12 by omega) (by omega) (by omega)
  have first := prime_power_cototient leftPrime leftExp
  have second := prime_power_cototient rightPrime rightExp
  rw [← leftEq] at first; rw [← rightEq] at second
  have equal : left ^ leftExp = right ^ rightExp := by omega
  have expNZ : leftExp ≠ 0 := by
    rintro rfl; simp only [zero_add, pow_one] at leftEq; exact notPrime (leftEq ▸ leftPrime)
  have divides : left ∣ right ^ rightExp := equal ▸ dvd_pow_self left expNZ
  have equalPrime := (Nat.prime_dvd_prime_iff_eq leftPrime rightPrime).mp (leftPrime.dvd_of_dvd_pow divides)
  rw [pow_succ] at leftEq rightEq
  rw [equal, equalPrime] at leftEq
  omega

theorem twice_odd_low_impossible {half : ℕ} (large : 1 < half) (odd : ¬ 2 ∣ half)
    (low : ¬ 4 ∣ (2 * half).totient) (shift : (2 * half + 12).totient = (2 * half).totient + 12)
    (sigmaShift : σ 1 (2 * half + 12) = σ 1 (2 * half) + 12) : False := by
  have laterOdd : ¬ 2 ∣ half + 6 := by omega
  have twice : 2 * half + 12 = 2 * (half + 6) := by omega
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two odd] at low shift
  rw [twice, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two laterOdd] at shift
  norm_num only [Nat.reduceSub, one_mul] at low shift
  obtain ⟨left, leftExp, leftPrime, leftMod, leftEq⟩ := odd_power_of_low_totient large odd low
  obtain ⟨right, rightExp, rightPrime, rightMod, rightEq⟩ := odd_power_of_low_totient
    (show 1 < half + 6 by omega) laterOdd (by omega)
  have first := prime_power_sigma_mod leftPrime leftMod (leftExp + 1)
  have second := prime_power_sigma_mod rightPrime rightMod (rightExp + 1)
  rw [← leftEq] at first; rw [← rightEq] at second
  have twoSigma : σ 1 2 = 3 := by rw [sigma_one_apply]; decide
  rw [twice, isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr laterOdd),
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr odd), twoSigma] at sigmaShift
  change (half + 2 * σ 1 half) % 4 = 3 at first
  change (half + 6 + 2 * σ 1 (half + 6)) % 4 = 3 at second
  omega

theorem four_dvd_both {start : ℕ} (large : 1 < start) (notPrime : ¬ start.Prime)
    (shift : (start + 12).totient = start.totient + 12)
    (sigmaShift : σ 1 (start + 12) = σ 1 start + 12) : 4 ∣ start.totient ∧ 4 ∣ (start + 12).totient := by
  suffices first : 4 ∣ start.totient by exact ⟨first, by omega⟩
  by_contra low
  by_cases four : 4 ∣ start
  · have eight : 8 ∣ start ∨ 8 ∣ start + 12 := by omega
    have phiEight : (8 : ℕ).totient = 4 := by decide
    rcases eight with divides | divides
    · exact low (phiEight ▸ Nat.totient_dvd_of_dvd divides)
    · have later := Nat.totient_dvd_of_dvd divides; rw [phiEight] at later; omega
  by_cases even : 2 ∣ start
  · obtain ⟨half, rfl⟩ := even
    have largeHalf : 1 < half := by
      have notTwo : 2 * half ≠ 2 := fun equal => notPrime (by rw [equal]; exact Nat.prime_two)
      omega
    exact twice_odd_low_impossible largeHalf (by omega) low shift sigmaShift
  exact odd_low_impossible large notPrime even low shift

theorem two_valuation {value : ℕ} (nonzero : value ≠ 0) : value.totient.factorization 2 =
    value.factorization 2 - 1 + ∑ prime ∈ value.primeFactors.erase 2, (prime - 1).factorization 2 := by
  let entry := fun prime : ℕ => prime ^ (value.factorization prime - 1) * (prime - 1)
  have product : value.totient = ∏ prime ∈ value.primeFactors, entry prime := by
    simpa only [Finsupp.prod, Nat.support_factorization, entry] using Nat.totient_eq_prod_factorization nonzero
  have positive (prime : ℕ) (member : prime ∈ value.primeFactors) : entry prime ≠ 0 := by
    have lower := (Nat.prime_of_mem_primeFactors member).two_le
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  rw [product, Nat.factorization_prod_apply positive]
  have oddTerms : (∑ prime ∈ value.primeFactors.erase 2, (entry prime).factorization 2) =
      ∑ prime ∈ value.primeFactors.erase 2, (prime - 1).factorization 2 := by
    apply sum_congr rfl; intro prime member
    have different := (mem_erase.mp member).1
    have isPrime := Nat.prime_of_mem_primeFactors (mem_erase.mp member).2
    have primePos := isPrime.two_le
    have notEven : ¬ 2 ∣ prime := fun divides => different ((Nat.prime_dvd_prime_iff_eq Nat.prime_two isPrime).mp divides).symm
    have oddPower : ¬ 2 ∣ prime ^ (value.factorization prime - 1) := fun divides => notEven (Nat.prime_two.dvd_of_dvd_pow divides)
    simp only [entry, Nat.factorization_mul (pow_ne_zero _ isPrime.ne_zero) (by omega : prime - 1 ≠ 0),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd oddPower, zero_add]
  by_cases hasTwo : 2 ∈ value.primeFactors
  · rw [← Finset.add_sum_erase _ _ hasTwo, oddTerms]
    simp [entry, Nat.prime_two.factorization]
  · have missing : ¬ 2 ∣ value := fun divides => hasTwo (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, divides, nonzero⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd missing, Nat.zero_sub, zero_add, ← oddTerms, erase_eq_of_notMem hasTwo]

theorem odd_support_bound {value : ℕ} (nonzero : value ≠ 0) :
    value.factorization 2 - 1 + (value.primeFactors.erase 2).card ≤ value.totient.factorization 2 := by
  rw [two_valuation nonzero]; apply Nat.add_le_add_left
  have lower (prime : ℕ) (member : prime ∈ value.primeFactors.erase 2) : 1 ≤ (prime - 1).factorization 2 := by
    have isPrime := Nat.prime_of_mem_primeFactors (mem_erase.mp member).2
    have positive := isPrime.two_le; have different := (mem_erase.mp member).1
    have notEven : ¬ 2 ∣ prime := fun divides => different ((Nat.prime_dvd_prime_iff_eq Nat.prime_two isPrime).mp divides).symm
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  simpa using sum_le_sum lower

theorem main : H1 → H2 → OMA.R_oeis_a056777_R1.H2 := by
  intro smaller larger start size composite many phiShift sigmaShift
  let weight := fun value : ℕ => value.factorization 2 - 1 +
    ∑ prime ∈ value.primeFactors.erase 2, (prime - 1).factorization 2
  have test (value power : ℕ) (positive : 0 < value) : 2 ^ power ∣ value.totient ↔ power ≤ weight value := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.totient_pos.mpr positive).ne', two_valuation positive.ne']
  obtain ⟨firstFour, lastFour⟩ := four_dvd_both size composite phiShift sigmaShift
  have startPos : 0 < start := by omega
  have laterPos : 0 < start + 12 := by omega
  have lowStart : 2 ≤ weight start := (test start 2 startPos).mp firstFour
  have lowLater : 2 ≤ weight (start + 12) := (test (start + 12) 2 laterPos).mp lastFour
  by_cases high : 8 ∣ start.totient
  · have laterNot : ¬ 8 ∣ (start + 12).totient := by omega
    have notLarge : ¬ 3 ≤ weight (start + 12) := fun bound => laterNot ((test (start + 12) 3 laterPos).mpr bound)
    exact larger start size composite many (by change weight (start + 12) = 2; omega)
      ((test start 3 startPos).mp high) phiShift sigmaShift
  · have notLarge : ¬ 3 ≤ weight start := fun bound => high ((test start 3 startPos).mpr bound)
    have highLater : 8 ∣ (start + 12).totient := by omega
    exact smaller start size composite many (by change weight start = 2; omega)
      ((test (start + 12) 3 laterPos).mp highLater) phiShift sigmaShift

theorem exact_split : OMA.R_oeis_a056777_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro exclude
    exact ⟨fun start size composite many _ _ => exclude start size composite many,
      fun start size composite many _ _ => exclude start size composite many⟩
  · rintro ⟨smaller, larger⟩; exact main smaller larger

end OMA.R_oeis_a056777_R1_H2_R1
