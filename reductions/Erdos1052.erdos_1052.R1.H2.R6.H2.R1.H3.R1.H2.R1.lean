import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1

/-! Reduce the valuation bound to finiteness of the contributing primes and a bound for each prime. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1

/-- Finitely many odd square divisors at the prime level can be linked
to a prime component of odd exponent through its successor. -/
def H1 : Prop :=
  {q : ℕ | q.Prime ∧ q ≠ 2 ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) ∧ q ^ 2 ∣ n ∧
    ∃ r ∈ n.primeFactors, Odd (n.factorization r) ∧ q ∣ 1 + r}.Finite

/-- For a prescribed odd prime square, bound the number of distinct
prime components of the unitary perfect multiples in the coprime case. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    q ^ 2 ∣ n → n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1.H2 := by
  intro primes fibers
  unfold H1 at primes
  let family := fun (q : ℕ) => {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) ∧ q ^ 2 ∣ n}
  have fin := primes.biUnion (fun q hq => show (family q).Finite from by
    obtain ⟨K, bound⟩ := fibers q hq.1 hq.2.1
    refine ((Set.finite_Iic K).biUnion fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset ?_
    rintro n ⟨hn, hc, hs⟩
    exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr (bound n hn hc hs)) ⟨hn,rfl⟩)
  obtain ⟨A, bound⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hc q hq hodd r hr s hs hrs d f _ _ hd hf _ _ he hg hlin
  have liftOdd (x t : ℕ) (h : q ∣ 1 + x ^ t)
      (e : ∃ k : ℕ, n.factorization x = t * (2 * k + 1)) :
      q ∣ 1 + x ^ n.factorization x := by
    obtain ⟨k, hk⟩ := e
    rw [hk, pow_mul, add_comm]
    exact h.trans (by simpa [add_comm] using
      (show Odd (2*k+1) from ⟨k,rfl⟩).nat_add_dvd_pow_add_pow (x ^ t) 1)
  have sq := (OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.square_dvd_prod_iff
    n.primeFactors (fun x => 1 + x ^ n.factorization x) hq).2
    (Or.inr ⟨r,hr,s,hs,hrs,Nat.dvd_gcd (liftOdd r d hd he) (liftOdd s f hf hg)⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at sq
  have cop := hq.coprime_iff_not_dvd.mpr (fun h => hodd
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have hsq := (cop.pow_left 2).dvd_of_dvd_mul_left sq
  apply bound
  apply Set.mem_image_of_mem
  refine Set.mem_biUnion (x := q) ⟨hq,hodd,n,hn,hc,hsq,?_⟩ ⟨hn,hc,hsq⟩
  rcases hlin with rfl | rfl
  · obtain ⟨k,hk⟩ := he
    exact ⟨r,hr,⟨k,by simpa using hk⟩,by simpa using hd⟩
  · obtain ⟨k,hk⟩ := hg
    exact ⟨s,hs,⟨k,by simpa using hk⟩,by simpa using hf⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1
