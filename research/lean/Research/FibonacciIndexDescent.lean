import Research.FibonacciExceptionalCrossRank
import Research.NegativeRankBudget

namespace FibonacciPairReservations

open FibonacciResidueRecipients FibonacciQuarticDirections FibonacciInertPayments FibonacciRecipientPacking

/-- Both reduced cofactor indices from every reciprocal pair belong to the index family. -/
def CoversReducedIndices (I J : Finset ℕ) : Prop :=
  ∀ i ∈ I, (i-2)/3 ∈ J ∧ (i+4)/3 ∈ J

private theorem negative_prime_factor {u : ℕ} (negative : u%8=3 ∨ u%8=5) :
    ∃ q, q.Prime ∧ q∣u ∧ (q%8=3 ∨ q%8=5) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases prime : u.Prime
    · exact ⟨u,prime,dvd_refl u,negative⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ u)).mp prime
    have negFactor : a%8=3 ∨ a%8=5 ∨ b%8=3 ∨ b%8=5 := by
      have table : ∀ i j : Fin 8, (i.val*j.val)%8=3 ∨ (i.val*j.val)%8=5 →
          i.val=3 ∨ i.val=5 ∨ j.val=3 ∨ j.val=5 := by decide +kernel
      apply table ⟨a%8,Nat.mod_lt _ (by decide)⟩ ⟨b%8,Nat.mod_lt _ (by decide)⟩
      simpa only [←Nat.mul_mod] using negative
    rcases (show (a%8=3 ∨ a%8=5) ∨ (b%8=3 ∨ b%8=5) by tauto) with first | second
    · obtain ⟨q,hq,d,r⟩ := ih a ha first
      exact ⟨q,hq,d.trans (dvd_mul_right a b),r⟩
    · obtain ⟨q,hq,d,r⟩ := ih b hb second
      exact ⟨q,hq,d.trans (dvd_mul_left b a),r⟩

/-- Any pair whose first index differs from 7 modulo 8 forces a smaller negative-class
prime into its own reduced indices, hence into the common lcm. -/
theorem earlier_negative_index {I J : Finset ℕ} (branch : ∀ i∈I, i%90=89)
    (covers : CoversReducedIndices I J) (positive : ∀ u∈J, 0<u) {i : ℕ}
    (hi : i∈I) (different : i%8≠7) :
    ∃ q ∈ negativeIndexPrimes (J.lcm id), q < i ∧ (q∣(i-2)/3 ∨ q∣(i+4)/3) := by
  obtain ⟨left,right⟩ := covers i hi
  have b := branch i hi
  have pick : ∃ u ∈ J, (u=(i-2)/3 ∨ u=(i+4)/3) ∧ (u%8=3 ∨ u%8=5) := by
    by_cases h : (i-2)/3%8=3 ∨ (i-2)/3%8=5
    · exact ⟨_,left,Or.inl rfl,h⟩
    · exact ⟨_,right,Or.inr rfl,by omega⟩
  obtain ⟨u,hu,which,neg⟩ := pick
  obtain ⟨q,qp,dvd,qr⟩ := negative_prime_factor neg
  have shape : u < i ∧ ¬3∣u ∧ ¬5∣u := by rcases which with rfl|rfl <;> omega
  have big : 5<q := by
    by_contra! h
    have eq : q=3 ∨ q=5 := by omega
    rcases eq with rfl|rfl
    · exact shape.2.1 dvd
    · exact shape.2.2 dvd
  have nz := Finset.lcm_ne_zero_iff.mpr (fun u h => (positive u h).ne')
  have dlcm : q∣J.lcm id := dvd.trans (Finset.dvd_lcm (f:=id) hu)
  exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,dlcm,nz⟩,big,qr⟩,
    (Nat.le_of_dvd (positive u hu) dvd).trans_lt shape.1,by rcases which with rfl | rfl <;> tauto⟩

/-- A negative paired rank descends strictly within the common negative prime support. -/
theorem negative_paired_rank_descent {I J : Finset ℕ} (branch : ∀ i∈I, i%90=89)
    (covers : CoversReducedIndices I J) (positive : ∀ u∈J, 0<u) {q : ℕ}
    (hq : q∈negativeIndexPrimes (J.lcm id)) (mem : q∈pairRanks I) :
    ∃ p ∈ negativeIndexPrimes (J.lcm id), p < q := by
  have neg := (Finset.mem_filter.mp hq).2.2
  rcases Finset.mem_union.mp mem with first|second
  · obtain ⟨p,hp,less,_⟩ := earlier_negative_index branch covers positive first (by omega)
    exact ⟨p,hp,less⟩
  · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp second
    obtain ⟨p,hp,less,_⟩ := earlier_negative_index branch covers positive hi (by omega)
    exact ⟨p,hp,by omega⟩

namespace MaxPairFamily
variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

/-- In a 27-pair family, all negative-class prime factors are simple in the
reduced-index lcm, and precisely the least one is outside the paired ranks. -/
theorem negative_root_and_squarefree (covers : CoversReducedIndices I J)
    (hne : (negativeIndexPrimes (J.lcm id)).Nonempty) :
    let A := negativeIndexPrimes (J.lcm id)
    A \ pairRanks I = {A.min' hne} ∧ ∀ q∈A, (J.lcm id).factorization q=1 := by
  apply NegativeRankBudget.exhausted_of_descent hne _ C.negative_occurrence_budget _
  · intro q hq
    have mem := (Finset.mem_filter.mp hq).1
    exact (Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd
      (Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')) (Nat.dvd_of_mem_primeFactors mem)
  · intro q hq hr
    exact negative_paired_rank_descent C.branch covers C.indexPos hq hr

/-- The least negative prime is exactly the Fibonacci rank of the large exceptional prime. -/
theorem exceptional_rank_is_least_prime (covers : CoversReducedIndices I J)
    {l : ℕ} (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l)
    (four : 4≤(J.lcm id).factorization l) (hne : (negativeIndexPrimes (J.lcm id)).Nonempty) :
    let q := (negativeIndexPrimes (J.lcm id)).min' hne
    PrimitiveAt l q ∧ l%12=5 ∧ Even (n.factorization l) ∧ ((l%5=2 ∨ l%5=3) → q∣l+1) := by
  let A := negativeIndexPrimes (J.lcm id)
  let q := A.min' hne
  have hq : q∈A := Finset.min'_mem A hne
  obtain ⟨only,all⟩ := C.negative_root_and_squarefree covers hne
  have out : q∉pairRanks I := by
    have mem : q∈A \ pairRanks I := by rw [show A \ pairRanks I={q} from only]; simp
    exact (Finset.mem_sdiff.mp mem).2
  simpa using C.exceptional_negative_rank (j:=0) active large four hq (by rw [all q hq]) (Or.inr out)

/-- An empty negative-prime support forces both Fibonacci primes in every pair to
be one modulo forty and fixes their two prime indices modulo 360. -/
theorem empty_negative_pair_residues (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) :
    (∀ i∈I, i%360=359 ∧ (i+2)%360=1 ∧ ((i-2)/3)%120=119 ∧ ((i+4)/3)%120=1) ∧
      ∀ b∈pairPool I, b%40=1 := by
  have all (i : ℕ) (hi : i∈I) : i%8=7 := by
    by_contra h
    obtain ⟨q,hq,_⟩ := earlier_negative_index C.branch covers C.indexPos hi h
    rw [empty] at hq
    exact Finset.notMem_empty q hq
  constructor
  · intro i hi
    have := all i hi
    have := C.branch i hi
    omega
  · intro b hb
    rcases Finset.mem_union.mp hb with first|second
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp first
      exact (pair_outside_forty (C.branch i hi) (all i hi)).2.2.1
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp second
      exact (pair_outside_forty (C.branch i hi) (all i hi)).2.2.2

end MaxPairFamily
end FibonacciPairReservations
