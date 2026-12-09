import Research.FibonacciIndexDescent
import Research.FibonacciSplitRanks

namespace FibonacciPairReservations.MaxPairFamily

open FibonacciResidueRecipients FibonacciQuarticDirections FibonacciRecipientPacking

/-- If the lcm has any negative prime factors, its least such prime `q` is the exact rank
of the unique exception `l`. The inert and split cases give different congruences for `l`. -/
theorem least_negative_rank_directions {n x y l : ℕ} {I J S : Finset ℕ}
    (C : MaxPairFamily n x y I J S) (covers : CoversReducedIndices I J)
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l)
    (four : 4≤(J.lcm id).factorization l) (hne : (negativeIndexPrimes (J.lcm id)).Nonempty) :
    let q := (negativeIndexPrimes (J.lcm id)).min' hne
    PrimitiveAt l q ∧ ((l%120=89 ∧ 8*q∣l-1) ∨ ((l%120=17 ∨ l%120=113) ∧ 6*q∣l+1)) := by
  let A := negativeIndexPrimes (J.lcm id)
  let q := A.min' hne
  have hq : q∈A := Finset.min'_mem A hne
  obtain ⟨pf, big, _⟩ := Finset.mem_filter.mp hq
  have qp := Nat.prime_of_mem_primeFactors pf
  have odd := qp.odd_of_ne_two (by omega)
  obtain ⟨rank, m12, _, inert⟩ := C.exceptional_rank_is_least_prime covers active large four hne
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have vals := C.exceptional_residues active four
  simp only [Finset.mem_insert,Finset.mem_singleton] at vals
  have reduced : l%120=89 ∨ l%120=17 ∨ l%120=113 := by omega
  refine ⟨rank,?_⟩
  rcases reduced with split | rest
  · left
    have div8 : 2^3∣l-1 := by omega
    have oddPart := FibonacciSplitRanks.odd_split_rank_dvd_div_two_pow lp (by omega) (Or.inr (by omega)) odd rank div8
    have mult := (Nat.dvd_div_iff_mul_dvd div8).mp oddPart
    exact ⟨split,by simpa [Nat.mul_comm] using mult⟩
  · right
    have div := inert (by omega)
    have div6 : 6∣l+1 := by omega
    have cop : q.Coprime 6 := qp.coprime_iff_not_dvd.mpr (by
      intro d
      have le := Nat.le_of_dvd (by decide : 0<6) d
      have eq : q=6 := by omega
      exact (by decide : ¬Nat.Prime 6) (eq ▸ qp))
    exact ⟨rest,cop.symm.mul_dvd_of_dvd_of_dvd div6 div⟩

end FibonacciPairReservations.MaxPairFamily
