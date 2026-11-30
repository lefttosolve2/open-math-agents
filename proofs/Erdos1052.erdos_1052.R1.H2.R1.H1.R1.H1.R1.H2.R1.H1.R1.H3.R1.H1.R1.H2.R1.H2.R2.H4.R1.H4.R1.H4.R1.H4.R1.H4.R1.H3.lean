import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-!
3 is the only repeated odd prime of the unitary perfect number n. In the class
v2(n) = 8k mod 16k the number 2^(8k)+1 divides 2^v2(n)+1, so each of its odd
factors divides n. A simple odd prime p of n contributes 1+p to the balance
product, which forces the odd factors of 1+p into n as well. For every k below
the forced primes end in a prime r other than 3 whose square divides n: either
r divides 1+p and 1+q for two distinct forced primes, or r^2 divides one 1+p.
Every divisibility and primality claim is checked by the Lean kernel.
Balance scaffolding after the merged proof of the sibling class bundle
(67, 103, 107, 89); the forced-prime chains here are new.
-/
namespace ForcedChains

private structure Balance (n : ℕ) : Prop where
  nz : n ≠ 0
  product : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n
  repeats : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3

private theorem simple {n p : ℕ} (h : Balance n) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (hd : p ∣ n) : n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd h.nz hd
  have lt : ¬ 2 ≤ n.factorization p := fun ge => h3 ((h.repeats p).mp
    ⟨hp, h2, (hp.pow_dvd_iff_le_factorization h.nz).mpr ge⟩)
  omega

private theorem component {n p : ℕ} (h : Balance n) (hp : p.Prime) (hd : p ∣ n) :
    1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← h.product]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q)
    (Nat.mem_primeFactors.mpr ⟨hp, hd, h.nz⟩)

private theorem child {n p q : ℕ} (h : Balance n) (hp : p.Prime) (h2 : p ≠ 2)
    (h3 : p ≠ 3) (hd : p ∣ n) (oddq : Nat.Coprime q 2) (edge : q ∣ 1+p) : q ∣ n := by
  have factor := component h hp hd
  rw [simple h hp h2 h3 hd, pow_one] at factor
  exact oddq.dvd_of_dvd_mul_left (edge.trans factor)

private theorem square {n p r : ℕ} (h : Balance n) (hp : p.Prime) (p2 : p ≠ 2)
    (p3 : p ≠ 3) (dp : p ∣ n) (hr : r.Prime) (r2 : r ≠ 2) (r3 : r ≠ 3)
    (edge : r ^ 2 ∣ 1+p) : False := by
  have cop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr r2)
  exact r3 ((h.repeats r).mp ⟨hr, r2, child h hp p2 p3 dp cop edge⟩)

private theorem collision {n p q r : ℕ} (h : Balance n)
    (hp : p.Prime) (p2 : p ≠ 2) (p3 : p ≠ 3) (dp : p ∣ n)
    (hq : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3) (dq : q ∣ n)
    (ne : p ≠ q) (hr : r.Prime) (r2 : r ≠ 2) (r3 : r ≠ 3)
    (ep : r ∣ 1+p) (eq : r ∣ 1+q) : False := by
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp,dp,h.nz⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq,dq,h.nz⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) sub
  rw [h.product] at both
  have d : (1+p)*(1+q) ∣ 2*n := by
    simpa [ne, simple h hp p2 p3 dp, simple h hq q2 q3 dq] using both
  have cop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr r2)
  have sq : r ^ 2 ∣ n := cop.dvd_of_dvd_mul_left
    ((by rw [pow_two]; exact Nat.mul_dvd_mul ep eq : r ^ 2 ∣ (1+p)*(1+q)).trans d)
  exact r3 ((h.repeats r).mp ⟨hr, r2, sq⟩)

private theorem seed {n k q : ℕ} (h : Balance n) (hk : 0 < k)
    (res : padicValNat 2 n % (16*k) = 8*k) (cop : Nat.Coprime q 2)
    (factor : q ∣ 2^(8*k)+1) : q ∣ n := by
  let a := n.factorization 2
  have hm : a % (2*(8*k)) = 8*k := by
    simpa [a, Nat.factorization_def _ Nat.prime_two, ← Nat.mul_assoc] using res
  have apos : 0 < a := by
    have := Nat.mod_le a (2*(8*k))
    omega
  have two : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.nz).mpr apos
  have decomp := Nat.div_add_mod a (2*(8*k))
  rw [hm] at decomp
  have ha : a = (8*k)*(2*(a / (2*(8*k)))+1) := by
    calc
      a = 2*(8*k)*(a / (2*(8*k))) + 8*k := decomp.symm
      _ = _ := by ring
  have layer : 2^(8*k)+1 ∣ 2^a+1 := by
    conv => rhs; rw [ha, pow_mul]
    simpa using (show Odd (2*(a / (2*(8*k)))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^(8*k)) 1
  have comp : 2^a + 1 ∣ 2*n := by
    simpa only [a, add_comm 1] using component h Nat.prime_two two
  exact cop.dvd_of_dvd_mul_left ((factor.trans layer).trans comp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem impossible {n k : ℕ} (h : Balance n) (hk : k ∈ ({1427, 1483, 1499, 1553, 1559, 1567} : Finset ℕ))
    (res : padicValNat 2 n % (16*k) = 8*k) : False := by
  have fromSeed {q : ℕ} := @seed n k q h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · have d593633 : 593633 ∣ n := fromSeed (by decide) res (by decide) (by decide +kernel)
    have d98939 : 98939 ∣ n := child h (by norm_num) (by decide) (by decide) d593633 (by decide) (by decide)
    have d97 : 97 ∣ n := child h (by norm_num) (by decide) (by decide) d98939 (by decide) (by decide)
    exact square (r := 7) h (by norm_num) (by decide) (by decide) d97 (by norm_num) (by decide) (by decide) (by decide)
  · have d379649 : 379649 ∣ n := fromSeed (by decide) res (by decide) (by decide +kernel)
    exact square (r := 5) h (by norm_num) (by decide) (by decide) d379649 (by norm_num) (by decide) (by decide) (by decide)
  · have d47969 : 47969 ∣ n := fromSeed (by decide) res (by decide) (by decide +kernel)
    have d13 : 13 ∣ n := child h (by norm_num) (by decide) (by decide) d47969 (by decide) (by decide)
    have d41 : 41 ∣ n := child h (by norm_num) (by decide) (by decide) d47969 (by decide) (by decide)
    exact collision (r := 7) h (by norm_num) (by decide) (by decide) d13 (by norm_num) (by decide) (by decide) d41 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · have d49697 : 49697 ∣ n := fromSeed (by decide) res (by decide) (by decide +kernel)
    have d257 : 257 ∣ n := fromSeed (by decide) res (by decide) (by decide +kernel)
    have d43 : 43 ∣ n := child h (by norm_num) (by decide) (by decide) d257 (by decide) (by decide)
    exact collision (r := 11) h (by norm_num) (by decide) (by decide) d49697 (by norm_num) (by decide) (by decide) d43 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · have d498881 : 498881 ∣ n := fromSeed (by decide) res (by decide) (by decide +kernel)
    have d67 : 67 ∣ n := child h (by norm_num) (by decide) (by decide) d498881 (by decide) (by decide)
    exact collision (r := 17) h (by norm_num) (by decide) (by decide) d498881 (by norm_num) (by decide) (by decide) d67 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · have d257 : 257 ∣ n := fromSeed (by decide) res (by decide) (by decide +kernel)
    have d702017 : 702017 ∣ n := fromSeed (by decide) res (by decide) (by decide +kernel)
    exact collision (r := 43) h (by norm_num) (by decide) (by decide) d257 (by norm_num) (by decide) (by decide) d702017 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)

end ForcedChains

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  refine ⟨0, ?_⟩
  rintro n hn reps ⟨k, hk, res⟩
  exact (ForcedChains.impossible
    ⟨hn.2.ne', OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, reps⟩ hk res).elim
