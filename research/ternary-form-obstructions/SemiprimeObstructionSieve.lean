import CompressedSieve
import SemiprimeFloorGap
import ResidualPrimePool

namespace TernaryObstructions
open Finset

/-- A length M² progression cannot sustain two obstruction primes at every
trial if the number of prime pairs with both entries at most M exceeds k. -/
theorem semiprime_cutoff {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) (M : ℕ)
    (many : P.card < (M.primeCounting+1).choose 2) :
    n < 125*((4*M+2*M^2+1)*primorial (2*M+1))^2 := by
  classical
  let Q := P.filter fun p => p≤M
  let W := P.filter fun p => M<p ∧ p≤M^2
  have sub : Q ⊆ Icc 1 M := fun p hp => mem_Icc.mpr
    ⟨(h.1 p (mem_filter.mp hp).1).1.one_le,(mem_filter.mp hp).2⟩
  have sm : Q.card≤M := by simpa using card_le_card sub
  by_contra! huge
  have upper := primorial_mono (show 2*Q.card+1≤2*M+1 by omega)
  have left : radius Q.card≤(4*M+1)*primorial (2*M+1) := Nat.mul_le_mul (by omega) upper
  have right := Nat.mul_le_mul_right (M^2) (Nat.mul_le_mul_left 2 (primorial_mono
    (show M≤2*M+1 by omega)))
  have bound := interval_incidence h M (M^2) ((Nat.mul_le_mul_left 125 (Nat.pow_le_pow_left
    (show radius Q.card+2*primorial M*M^2 ≤ (4*M+2*M^2+1)*primorial (2*M+1) by
      convert Nat.add_le_add left right using 1;ring) 2)).trans huge)
  have gap := semiprime_floor_gap M W (fun p hp => ⟨(h.1 p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2.1⟩)
  change 2*M^2 ≤ 2*P.card + 2*∑ p∈W, M^2/p at bound
  omega

end TernaryObstructions
