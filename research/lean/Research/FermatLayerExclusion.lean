import Research.FermatBinarySimpleChains
import Research.FermatFibonacciRank

namespace FibonacciPairReservations.MaxPairFamily

open FibonacciQuarticDirections FibonacciResidueRecipients FibonacciRecipientPacking

variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)

include C

/-- When negative prime directions occur, the reciprocal budget and their least
Fibonacci rank exclude all binary layers through twelve. -/
theorem negative_support_large_binary_layer
    (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (covers : CoversReducedIndices I J)
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (budget : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000) (hne : (negativeIndexPrimes (J.lcm id)).Nonempty) :
    13 ≤ (n.factorization 2).factorization 2 := by
  by_contra! low
  obtain ⟨choices,_⟩ := C.actual_small_fermat_layers two sixteen binary active large four budget (by omega)
  have vals : l=59649589127497217 ∨ l=1238926361552897 ∨ l=45592577 := by tauto
  have r257 : l%960=257 := by rcases vals with rfl|rfl|rfl <;> decide
  let q := (negativeIndexPrimes (J.lcm id)).min' hne
  obtain ⟨rank,dirs⟩ := C.actual_root_directions sixteen binary covers active large four hne
  have d6 : 6*q ∣ l+1 := (dirs.resolve_left (by omega)).2
  have div3 : q∣(l+1)/3 := by
    have d3 : 3*q ∣ l+1 := dvd_trans (by exact ⟨2,by ring⟩) d6
    apply (Nat.dvd_div_iff_mul_dvd (show 3∣l+1 by omega)).mpr
    simpa [Nat.mul_comm] using d3
  exact FermatFibonacciRank.no_division_at_third vals (rank.2.1.trans (Nat.fib_dvd _ _ div3))

/-- In the extremal 27-pair family a large fourth-power index forces both a
multiple of 1048576 in the binary exponent and a stronger congruence on the prime. -/
theorem actual_large_binary_layer
    (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (budget : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000) :
    20 ≤ (n.factorization 2).factorization 2 ∧ 1048576 ∣ n.factorization 2 ∧ 4194304 ∣ l-1 := by
  have power := C.actual_binary_exponent_dvd_1048576 two sixteen binary active large four budget
  have pos := Nat.prime_two.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors two)
  have bottom := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp
    (show 2^20 ∣ n.factorization 2 from power)
  have row := (C.actual_binary_exception sixteen binary active large four).1
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  exact ⟨bottom,power,FermatRowRecipients.strengthened_two_power lp (by omega) (by decide : 2≤20) power row⟩

end FibonacciPairReservations.MaxPairFamily
