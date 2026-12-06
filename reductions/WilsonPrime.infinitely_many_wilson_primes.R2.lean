import FormalConjectures.Wikipedia.WilsonPrime

/-!
For a finite set of primes with product M, a single corrected power sum
determines each local Wilson quotient modulo its prime. In the interval
(N,2N], the exponent 2*N! is a multiple of every p-1 and a unit modulo
every such p (N≥2). Thus a repeated prime factor of one explicit gcd
detects a Wilson prime in the interval.
-/
-- Credit: @magnusbjorklof
open Finset
namespace OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2

/-- Power-sum congruence at a prime in the product. -/
def H1 : Prop := ∀ (s : Finset ℕ), (∀ q ∈ s, q.Prime) →
    ∀ p E k : ℕ, p ∈ s → Odd p → E=(p-1)*k → 0 < k →
    let M := ∏ q ∈ s, q
    let C := fun q => ∏ r ∈ s.erase q, r
    ((∑ i ∈ range M, i^E) + ∑ q ∈ s, C q) ≡
      M+(∑ q ∈ s, C q*q^E)+M*k*(((p-1).factorial+1)/p) [MOD p*p]

/-- A common power sum has excess divisibility on arbitrarily high intervals. -/
def H2 : Prop := ∀ L : ℕ, ∃ N ≥ max L 2,
    let s := (Ioc N (2*N)).filter Nat.Prime
    let M := ∏ q ∈ s, q
    let E := 2*N.factorial
    let C := fun q => ∏ r ∈ s.erase q, r
    let A := (∑ i ∈ range M, i^E) + ∑ q ∈ s, C q
    let B := M + ∑ q ∈ s, C q*q^E
    ¬ Squarefree (Nat.gcd (M*M) ((B:ℤ)-A).natAbs)

theorem main : H1 → H2 → type_of% @WilsonPrime.infinitely_many_wilson_primes := by
  intro test excess
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨N,hN,bad⟩ := excess L
  let s := (Ioc N (2*N)).filter Nat.Prime
  let M := ∏ q ∈ s, q
  let E := 2*N.factorial
  let C := fun q => ∏ r ∈ s.erase q, r
  let A := (∑ i ∈ range M, i^E) + ∑ q ∈ s, C q
  let B := M + ∑ q ∈ s, C q*q^E
  change ¬ Squarefree (Nat.gcd (M*M) ((B:ℤ)-A).natAbs) at bad
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨p,hp,p2⟩ := bad
  have pm := hp.dvd_mul.mp (((Dvd.intro p rfl).trans p2).trans (Nat.gcd_dvd_left _ _))
  have pM : p ∣ M := pm.elim id id
  have prime (q : ℕ) (hq : q ∈ s) := (mem_filter.mp hq).2
  obtain ⟨q,hq,pq⟩ := hp.prime.exists_mem_finset_dvd (f := id) pM
  have eq := (Nat.prime_dvd_prime_iff_eq hp (prime q hq)).mp pq
  subst q
  obtain ⟨nlt,le⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  have p3 : 2 < p := by omega
  have po := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨j,hj⟩ := po
  have jF : j ∣ N.factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨k,hk⟩ := jF
  have e : E=(p-1)*k := by
    have e' : p-1=2*j := by omega
    dsimp [E]; rw [e',hk]; ring
  have kp : 0 < k := by
    have := Nat.factorial_pos N
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
    omega
  have noE : ¬ p ∣ E := by
    intro dv
    rcases hp.dvd_mul.mp dv with two | fac
    · exact Nat.not_dvd_of_pos_of_lt (by decide) p3 two
    · exact nlt.not_ge (hp.dvd_factorial.mp fac)
  have noK : ¬ p ∣ k := fun dv => noE (e ▸ dvd_mul_of_dvd_right dv _)
  have noC : ¬ p ∣ C p := by
    intro dv
    obtain ⟨q,hq',pq⟩ := hp.prime.exists_mem_finset_dvd (f := id) dv
    exact (mem_erase.mp hq').1 ((Nat.prime_dvd_prime_iff_eq hp (prime q (mem_erase.mp hq').2)).mp pq).symm
  have comp : A ≡ B [MOD p*p] := by
    rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    exact p2.trans (Nat.gcd_dvd_right _ _)
  have congr := test s prime p E k hq ⟨j,hj⟩ e kp
  change A ≡ B+M*k*(((p-1).factorial+1)/p) [MOD p*p] at congr
  have zero := Nat.add_modEq_left_iff.mp (congr.symm.trans comp)
  have fac : p*C p=M := mul_prod_erase s id hq
  rw [← fac,mul_assoc,mul_assoc,Nat.mul_dvd_mul_iff_left hp.pos] at zero
  have dvdW := (hp.dvd_mul.mp ((hp.dvd_mul.mp zero).resolve_left noC)).resolve_left noK
  refine ⟨p,⟨hp,?_⟩,by omega⟩
  have ordinary : p ∣ (p-1).factorial+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,
      (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp,neg_add_cancel]
  rw [pow_two,← Nat.mul_div_cancel' ordinary,Nat.mul_dvd_mul_iff_left hp.pos]
  exact dvdW

end OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2
