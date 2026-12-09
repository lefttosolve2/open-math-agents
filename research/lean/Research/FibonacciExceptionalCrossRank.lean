import Research.FibonacciSelfPayments

namespace FibonacciPairReservations.MaxPairFamily

open FibonacciInertPayments FibonacciQuarticDirections FibonacciRecipientPacking FibonacciResidueRecipients

variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

/-- An occurrence left over after reserving the paired ranks is the Fibonacci rank
of the exceptional prime itself. This identifies its residue and the supplying row. -/
theorem exceptional_negative_rank {l q j : ℕ} (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (neg : q∈negativeIndexPrimes (J.lcm id)) (level : j+1≤(J.lcm id).factorization q)
    (unreserved : j≠0 ∨ q∉pairRanks I) :
    PrimitiveAt l (q^(j+1)) ∧ l%12=5 ∧ Even (n.factorization l) ∧
      ((l%5=2 ∨ l%5=3) → q^(j+1)∣l+1) := by
  obtain ⟨pf,big,mod8⟩ := Finset.mem_filter.mp neg
  have qp := Nat.prime_of_mem_primeFactors pf
  obtain ⟨b,bp,hb,b3,pr⟩ := negative_primitive qp big mod8 j
  have nz := Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')
  obtain ⟨u,hu,du⟩ := lcm_level C.indexPos qp ((qp.pow_dvd_iff_le_factorization nz).mpr level)
  have sig : ∃ u∈J, b∣u.fib := ⟨u,hu,pr.2.1.trans (Nat.fib_dvd _ _ du)⟩
  have mem := C.rows b bp sig
  have positive := bp.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors mem)
  have size : 5<q^(j+1) := big.trans_le (by simpa using Nat.pow_le_pow_right qp.pos (by omega : 1≤j+1))
  have even := negative_primitive_even C.positive C.three C.five C.balance mem b3 size pr
  have repeated := C.repeated b bp hb (by obtain ⟨k,hk⟩ := even; omega)
  have out : b∉insert x (insert y (pairPool I)) := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · have := C.donorX.residue; omega
    rcases Finset.mem_insert.mp h with rfl | h
    · have := C.donorY.residue; omega
    by_cases zero : j=0
    · subst j
      obtain ⟨r,hr,rank⟩ := paired_rank_mem C.branch h
      have eq := pr.unique rank
      simp only [zero_add,pow_one] at eq
      exact unreserved.resolve_left (by simp) (eq.symm ▸ hr)
    · apply paired_not_upper (j:=j-1) C.branch C.pairPrimes h qp
      convert pr using 1
      congr 1
      omega
  have e := Finset.mem_sdiff.mpr ⟨repeated,out⟩
  rw [C.unique_unreserved active large four,Finset.mem_singleton] at e
  subst b
  have b4 := C.squares l bp hb sig
  exact ⟨pr,by omega,even,fun inert => rank_dvd_index pr
    (FibonacciPrimePowerLayers.inert_dvd_fib_successor bp hb inert) (by omega)⟩

/-- An exceptional prime outside five modulo twelve removes even the one unused negative-rank allowance. -/
theorem negative_structure_of_exceptional_residue {l : ℕ} (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (res : l%12≠5) :
    ∀ q∈negativeIndexPrimes (J.lcm id), q∈pairRanks I ∧ (J.lcm id).factorization q=1 := by
  intro q hq
  have pos := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
    (Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne'))
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
  change 0 < (J.lcm id).factorization q at pos
  constructor
  · by_contra h
    exact res (C.exceptional_negative_rank (j:=0) active large four hq (by omega) (Or.inr h)).2.1
  · by_contra h
    exact res (C.exceptional_negative_rank (j:=1) active large four hq (by omega) (Or.inl (by decide))).2.1

end FibonacciPairReservations.MaxPairFamily

#print axioms FibonacciPairReservations.MaxPairFamily.exceptional_negative_rank
#print axioms FibonacciPairReservations.MaxPairFamily.negative_structure_of_exceptional_residue
